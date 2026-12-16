// Integer verifier for mixed-layer certificates.
// Compile with -DRANK=5 -DGROUPS=7, then pipe the decompressed certificate.
// IDs index the small sets then the large sets, in lexicographic order.
#ifndef RANK
#define RANK 5
#endif
#ifndef GROUPS
#define GROUPS 7
#endif
// No LP-library code. The program fails closed on malformed input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = uint64_t;
using Wide = __int128;
using I = long long;
constexpr int m = RANK*GROUPS-1;
static_assert(RANK >= 2 && GROUPS >= 2 && m <= 60);
constexpr Mask initial=(Mask(1)<<(GROUPS-1))-1;
constexpr long long comb(int n,int j){
    long long t=1;
    for(int q=1; q<=j; ++q)t=t*(n-q+1)/q;
    return t;
}
static_assert(comb(m+1,RANK)<30000000LL);
constexpr Mask all = (Mask(1) << m) - 1;
std::vector<Mask> sets;
std::unordered_map<Mask, int> code;
std::size_t small, line_number = 0;

[[noreturn]] void reject(const char *msg){
    std::cerr << "invalid at line " << line_number << " (" << msg << ")\n";
    std::exit(1);
}
void expect(bool b, const char* msg) { if (!b) reject(msg); }
void generate(int from, int more, Mask s=0){
    if (!more) {
        expect(code.emplace(s, static_cast<int>(sets.size())).second,"duplicate set");
        sets.push_back(s);
        return;
    }
    for (int j=from; j<=m-more; ++j) generate(j+1,more-1,s|(Mask(1)<<j));
}
// A can be obtained from B by shifts to smaller labels.
bool compact(Mask a, Mask b){
    int balance=0;
    for(int j=0;j<m;++j) {
        balance+=int((a>>j)&Mask(1))-int((b>>j)&Mask(1));
        if(balance<0) return false;
    }
    return balance==0;
}
int meet(int a,int b){
    int x=0,y=0,z=0;
    Mask out=0;
    for(int j=0;j<m;++j){
        x+=(sets[a]>>j)&Mask(1); y+=(sets[b]>>j)&Mask(1);
        if(std::max(x,y)>z) {out|=Mask(1)<<j;++z;}
    }
    expect(z==RANK && code.count(out),"meet");
    return code.at(out);
}
// Assign each requested label the largest free label no greater than it.
// A greedy failure is a genuine obstruction by the prefix condition.
bool room(int t,int i,const std::vector<int>& right,int mult){
    if(t+static_cast<int>(right.size())*mult!=GROUPS) return false;
    Mask left=all;
    auto put=[&left](int id){
        Mask now=sets[id];
        while(now){
            Mask request=now&(~now+Mask(1));
            Mask options=left&((request<<1)-Mask(1));
            if(!options) return false;
            Mask slot=Mask(1)<<(63-__builtin_clzll(options));
            left^=slot;
            now^=request;
        }
        return true;
    };
    for(int a=0;a<t;++a) if(!put(i))return false;
    for(int v:right) for(int a=0;a<mult;++a) if(!put(v))return false;
    return __builtin_popcountll(left)==t-1;
}
std::vector<I> parse(const std::string& raw){
    expect(raw.size()<=192,"long line");
    std::vector<I> out;
    I v=0;
    bool started=false;
    for(unsigned char c:raw){
        if(c==' '||c=='\r'||c=='\t'){
            if(started) out.push_back(v);
            v=0;started=false;
        }else{
            expect('0'<=c&&c<='9'&&v<100000000000000000LL,"unsigned decimal required");
            v=v*10+(c-'0');started=true;
        }
    }
    if(started)out.push_back(v);
    return out;
}
int main(){
    std::ios::sync_with_stdio(false);
    generate(0,RANK-1); small=sets.size(); generate(0,RANK);
    expect(small==comb(m,RANK-1) && sets.size()-small==comb(m,RANK),"universe");
    std::string raw;
    expect(bool(std::getline(std::cin,raw)),"header");
    line_number=1;
    auto head=parse(raw);
    expect(head.size()==4 && head.at(0)==RANK && head.at(1)==GROUPS && head.at(2)>0,"parameters");
    const I scale=head[2], margin=head[3];
    int S=0,D=0;
    for(int i=0;i<int(sets.size());++i){
        if (i<int(small)) S+=bool(sets[i]&initial);
        else D+=!(sets[i]&initial);
    }
    expect(S==comb(m,RANK-1)-comb(m-GROUPS+1,RANK-1) && D==comb(m-GROUPS+1,RANK),"weights");
    int gcd=std::gcd(S,D);
    int P=D/gcd,Q=S/gcd;
    std::vector<Wide> balance(sets.size());
    for(size_t i=0;i<sets.size();++i)balance[i]=Wide(scale)*(i<small?-P:Q);
    std::array<int,GROUPS> counts{};
    while(std::getline(std::cin,raw)){
        ++line_number;
        expect(line_number<=10000001,"row limit");
        auto row=parse(raw);
        expect(3<=row.size() && row.size()<=GROUPS+2,"row length");
        const I w=row[0];
        expect(w>0 && row[1]<GROUPS,"weight or repeat");
        int t=int(row[1]); ++counts[t];
        for(size_t p=2;p<row.size();++p)expect(row[p]<I(sets.size()),"ID");
        int i=int(row[2]); std::vector<int> right(row.begin()+3,row.end());
        balance[i]+=w;
        for(int j:right)balance[j]-=w;
        if(!t && right.size()==1 && (i<int(small))==(right[0]<int(small))){
            int a=i,b=right[0]; if(a<int(small))std::swap(a,b);
            expect(compact(sets[a],sets[b]),"wrong direction");
            continue;
        }
        expect(i<int(small),"large source");
        for(int j:right)expect(j>=int(small),"small target");
        if(t) {
            expect(room(t,i,right,1),"path scheduling");
            for(size_t z=1;z<right.size();++z)balance[meet(right[z-1],right[z])]+=w;
        }else if(right.size()==1){
            bool ok=false;
            for(int a=1;a<GROUPS;++a)ok=ok||room(a,i,right,GROUPS-a);
            expect(ok,"repeat scheduling");
        }else expect(room(GROUPS-int(right.size()),i,right,1),"scheduling");
    }
    expect(std::cin.eof(),"input error");
    int tight=0;
    for(size_t i=0;i<sets.size();++i){
        bool saturated=(i<small)==bool(sets[i]&initial);
        if(saturated) {expect(balance[i]==0,"saturated coordinate");++tight;}
        else expect(balance[i]>=margin,"residual");
    }
    expect(tight==S+D,"saturation count");
    std::cout << "OK " << line_number-1 << " rows, " << sets.size() << " coordinates, "
              << tight << " saturated. Weight " << P << "/" << Q
              << ", margin at least " << margin << "/" << scale << "/" << Q << ".\n"
              << "Counts by t:";
    for(int i:counts)std::cout << " " << i;
    std::cout << "\n";
}
