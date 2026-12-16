#!/usr/bin/env python3
"""Fresh Lean build, split only at imports. No previous project cache is used."""
import concurrent.futures as cf
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
LAYERS = (ROOT / 'formal',)
FILES = {p.stem: p for layer in LAYERS for p in layer.glob('*.lean')}
PINS = json.loads((LAYERS[0] / 'lake-manifest.json').read_text())['packages']
SOURCES = {k: v['source'] for k, v in json.loads((ROOT / 'verification.json').read_text())['evidence'].items()}
EXPECTED = set((LAYERS[0] / 'Axiomas.txt').read_text().splitlines())
EXPECTED_COUNT = sum(len(re.findall(rb'^#print axioms ', p.read_bytes(), re.M)) for p in FILES.values())
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
sys.setrecursionlimit(12000)
SHARDS = {5: 2, 6: 4, 7: 9}
FINAL = ('FiveSets', 'Exact55', 'FiveSixSets', 'Exact56', 'FiveSevenSets', 'Exact57')

def require(test, message):
    if not test:
        raise RuntimeError(message)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def imports(path):
    with path.open('rb') as src:
        lines = src.read(1048576).decode('utf-8', 'ignore')
    return set(re.findall(r'^import[ \t]+([\w.]+)\s*$', lines, re.M))


DEPS = {n: imports(p) & FILES.keys() for n, p in FILES.items()}


@functools.cache
def closure(name):
    return {name}.union(*(closure(i) for i in DEPS[name]))


def union(names):
    return set().union(*(closure(n) for n in names))


def plan():
    """Disjoint sets linked by import dependencies, with final assembly on a fresh machine."""
    shared={'Audit','Swift','WideAudit','WideSwift','Transitions','BookNotation'} & FILES.keys()
    work={'common':union(shared)}
    needs={'common':[]}
    for k,parts in SHARDS.items():
        key='K'+str(k)
        label={5:'',6:'Six',7:'Seven'}[k]
        expr=label+r'(Init\d+|BatchL\d+)'
        work[key]={n for n in FILES if re.fullmatch(expr,n)}
        needs[key]=['common']
        for j in range(parts):
            h=f'{key}-part{j+1}'
            work[h]={n for n in FILES if (m:=re.fullmatch(label+r'Batch([CZ])(\d+)',n)) and
                      (int(m[2])-int(m[1]=='C'))%parts==j}
            needs[h]=['common',key]
    needs['report']=list(work)
    work['report']=set(FINAL)
    require(len(FILES)==sum(map(len,work.values())), 'wrong size')
    require(FILES.keys()==SOURCES.keys()==union(FINAL)==set().union(*work.values()), 'source inventory mismatch')
    for group, members in work.items():
        available=members.union(*(work[g] for g in needs[group]))
        require(members and not union(members)-available,'missing inputs for '+group)
    return work,needs


def reports(text):
    lines = []
    for line in text.splitlines():
        if match := REPORT.fullmatch(line):
            names = set((match[2] or '').split(', ')) - {''}
            require(names <= ALLOWED and line in EXPECTED, f'unknown axiom report: {line}')
            lines.append(line)
    return lines


def batch(names, work, env, jobs):
    # Never substitute a downloaded project build for any file owned by this batch.
    def build(name):
        start = time.monotonic()
        path = FILES[name]
        obj = work / (name + '.olean')
        require(not obj.exists(), f'pre-existing object {name}')
        dest = work / path.name
        shutil.copyfile(path, dest)
        require(sha(dest) == SOURCES[name], 'changed source ' + name)
        cmd = ['lean', '-t0', '-j2', '-s262144', '-o', obj.name, dest.name]
        result = sp.run(cmd, cwd=work, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        if result.returncode or name in FINAL:
            print(result.stdout, flush=True)
        result.check_returncode()
        lines = reports(result.stdout)
        count = len(re.findall(rb'^#print axioms ', dest.read_bytes(), re.M))
        require(len(lines) == count, 'missing axiom reports for ' + name)
        return dict(source=SOURCES[name], olean=sha(obj), axioms=lines,
                    seconds=round(time.monotonic() - start, 2))

    pending, running, done = set(names), {}, {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = [n for n in pending if not (DEPS[n] & names) - done.keys()]
            for n in sorted(ready)[:jobs - len(running)]:
                pending.remove(n)
                running[pool.submit(build, n)] = n
            require(running, 'cyclic imports')
            for task in cf.wait(running, return_when=cf.FIRST_COMPLETED)[0]:
                name = running.pop(task)
                done[name] = task.result()
                print(f"{len(done)}/{len(names)}  {name}  {done[name]['seconds']:.2f} s", flush=True)
    return done


def verify_bridge(work, env, out):
    """Compile the restricted upstream statement using the current run's objects."""
    name = 'Check1020'
    shutil.copyfile(ROOT / 'review' / (name + '.lean'), work / (name + '.lean'))
    result = sp.run(['lean', '-j2', '-s262144', '-o', name + '.olean', name + '.lean'],
                    cwd=work, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    print(result.stdout, flush=True)
    result.check_returncode()
    expected = "'Erdos1020.check_1020' depends on axioms: [propext, Classical.choice, Quot.sound]"
    lines = [line for line in result.stdout.splitlines() if REPORT.fullmatch(line)]
    require(lines == [expected] and 'sorryAx' not in result.stdout, 'unexpected bridge axiom report')
    replay = sp.run(['leanchecker', '-v', name], cwd=work, env=env, text=True,
                    stdout=sp.PIPE, stderr=sp.STDOUT)
    print(replay.stdout, flush=True)
    replay.check_returncode()
    require('replaying ' + name in replay.stdout, 'missing replay of the review bridge')
    (out / 'Check1020.txt').write_text(result.stdout)
    (out / 'Check1020-replay.txt').write_text(replay.stdout)
    return expected


def final_check(work, env, all_data, out):
    require(all_data.keys() == FILES.keys(), 'incomplete project')
    lines = [line for n in sorted(all_data) for line in all_data[n]['axioms']]
    require(EXPECTED and len(lines) == EXPECTED_COUNT and set(lines) == EXPECTED, 'axiom inventory mismatch')
    for n in FINAL:
        sp.run(['leanchecker', '-v', n], cwd=work, env=env, check=True)
    bridge_line = verify_bridge(work, env, out)
    names=[]
    for k in SHARDS:
        stem={5:'Five',6:'FiveSix',7:'FiveSeven'}[k]
        names.extend(stem+'.'+v for v in ['counted',f'local5{k}',f'erdos_1020_5_{k}',
                                              f'value5{k}',f'extremizers5{k}',f'before5{k}',f'after5{k}'])
    audit=work/'CheckPublished.lean'
    deps=''.join(f'import Exact5{k}\n' for k in SHARDS)
    audit.write_text(deps+''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
    check=sp.run(['lean','-j2','-s262144',audit.name],cwd=work,env=env,
                 stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    print(check.stdout,flush=True)
    check.check_returncode()
    focus=reports(check.stdout)
    for k in SHARDS:
        stem={5:'Five',6:'FiveSix',7:'FiveSeven'}[k]
        b,before,after={5:(26,42504,47081),6:(31,118755,120646),7:(37,278256,300566)}[k]
        for tag,n,value in [('before',b,before+1),('after',b+1,after+1)]:
            src=work/'Altered.lean'
            src.write_text(f'import Exact5{k}\nexample : Erdos1020.f {n} 5 {k} = {value} := {stem}.{tag}5{k}\n')
            p=sp.run(['lean','-j2','-s262144',src.name],cwd=work,env=env,
                     stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            require(p.returncode!=0 and str(value) in p.stdout and str(value-1) in p.stdout and
                    'type mismatch' in p.stdout.lower(),'altered control failed '+p.stdout[:450])
            print('Rejected altered value',k,n,value,flush=True)
            (out/f'negative-{k}-{tag}.txt').write_text(p.stdout)
    require([REPORT.fullmatch(line)[1] for line in focus] == names, 'missing final queries')
    (out / 'five-sets.txt').write_text(check.stdout)
    (out / 'all-axioms.txt').write_text('\n'.join(lines) + '\n')
    header = (f"Commit {os.environ['GITHUB_SHA']}\nRun {os.environ['GITHUB_RUN_ID']}\n"
              f"{len(all_data)} project modules built from source, {len(lines)} axiom queries, "
              f"{len(EXPECTED)} distinct reports.\n"
              "Kernel replay of all six final modules and the separate review bridge passed.\n"
              "Verified the three specializations (5,5), (5,6) and (5,7). Six altered values rejected.\n")
    print(header, flush=True)
    with open(os.environ['GITHUB_STEP_SUMMARY'], 'a') as summary:
        summary.write('## Five-sets\n\n' + header + '\n~~~text\n' + '\n'.join([bridge_line, *focus]) + '\n~~~\n')
    (out / 'summary.txt').write_text(header)
    (out / 'build.json').write_text(json.dumps(all_data, sort_keys=True, indent=2) + '\n')


def pack(folder, members, target):
    sp.run(['tar', '-I', 'zstd -T2 -3', '-cf', str(target), '--', *sorted(members)],
           cwd=folder, check=True)


def unpack(archive, folder):
    sp.run(['tar', '--zstd', '-xf', str(archive), '--no-same-owner', '--no-same-permissions'],
           cwd=folder, check=True)
    archive.unlink()  # only this job's private download


def libraries(folder, outgoing, incoming, is_common):
    """Use only the libraries obtained from pinned dependencies by the first job."""
    folder.mkdir()
    if is_common:
        for pkg in PINS:
            name = pkg['name']
            repo = LAYERS[0] / '.lake/packages' / name
            revision = sp.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
            require(revision == pkg['rev'], f'wrong revision of {name}')
            sp.run(['git', 'diff', '--exit-code', '--quiet', 'HEAD'], cwd=repo, check=True)
            print(name, revision, flush=True)
            lib = repo / '.lake/build/lib/lean'
            if lib.is_dir():
                shutil.copytree(lib, folder / name)
        pack(folder, [p.name for p in folder.iterdir()], outgoing / 'libraries.tar.zst')
    else:
        unpack(incoming / 'libraries.tar.zst', folder)
    libs = [folder / p['name'] for p in PINS if (folder / p['name']).is_dir()]
    require(folder / 'mathlib' in libs, 'Mathlib missing')
    prefix = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip())
    return libs + [prefix / 'lib/lean']


def main(group):
    groups, needs = plan()
    if group == 'plan':
        for name, members in groups.items():
            print(name, len(members), 'needs', ', '.join(needs[name]) or 'no local objects')
        return
    base = Path(os.environ['RUNNER_TEMP']).resolve()
    incoming, work, outgoing = (base / n for n in ('incoming', 'work', 'outgoing'))
    work.mkdir()
    outgoing.mkdir()
    version = sp.check_output(['lean', '--version'], text=True).strip()
    require('version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,
            'unexpected Lean version ' + version)
    print(group, version, os.environ['GITHUB_SHA'], flush=True)
    libraries_dir = base / 'deps'
    libraries_path = libraries(libraries_dir, outgoing, incoming, group == 'common')
    env = dict(os.environ, LEAN_NUM_THREADS='2',
               LEAN_PATH=os.pathsep.join(map(str, [work, *libraries_path])))
    identity = dict(sha=os.environ['GITHUB_SHA'], run=os.environ['GITHUB_RUN_ID'], lean=version)
    data = {}
    for g in needs[group]:
        doc = json.loads((incoming / (g + '.json')).read_text())
        archive = incoming / (g + '.tar.zst')
        require(doc['identity'] == identity and doc['archive'] == sha(archive), 'wrong input ' + g)
        require(doc['modules'].keys() == groups[g], 'wrong module list ' + g)
        unpack(archive, work)
        data.update(doc['modules'])
    require({p.name for p in work.iterdir()} == {n + '.olean' for n in data}, 'unexpected inputs')
    for n, entry in data.items():
        require(entry['source'] == SOURCES[n] and entry['olean'] == sha(work / (n + '.olean')),
                f'wrong source or object digest for {n}')
    print(f'Checked {len(data)} inputs. Building {len(groups[group])} modules.', flush=True)
    # Large imported environments share memory. Assemble the final modules one at a time.
    fresh = batch(groups[group], work, env, 1 if group == 'report' else 2)
    if group == 'report':
        final_check(work, env, {**data, **fresh}, outgoing)
    else:
        target = outgoing / (group + '.tar.zst')
        pack(work, [n + '.olean' for n in fresh], target)
        doc = dict(identity=identity, archive=sha(target), modules=fresh)
        (outgoing / (group + '.json')).write_text(json.dumps(doc, sort_keys=True) + '\n')


if __name__ == '__main__':
    main(sys.argv[1])
