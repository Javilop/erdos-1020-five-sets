// Second, standalone certificate verifier for five disjoint five-sets.
// Usage: gzip -dc path_5_5.txt.gz | ./blocks
// Labels 0..23. IDs first index the 4-sets, then the 5-sets, in lexicographic order.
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

using Mask = uint32_t;
using Wide = __int128;
using I = long long;
constexpr int m = 24;
constexpr Mask all = (1u << m) - 1;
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
    for (int j=from; j<=m-more; ++j) generate(j+1,more-1,s|(1u<<j));
}
// A can be obtained from B by shifts to smaller labels.
bool compact(Mask a, Mask b){
    int balance=0;
    for(int j=0;j<m;++j) {
        balance+=int((a>>j)&1u)-int((b>>j)&1u);
        if(balance<0) return false;
    }
    return balance==0;
}
int meet(int a,int b){
    int x=0,y=0,z=0;
    Mask out=0;
    for(int j=0;j<m;++j){
        x+=(sets[a]>>j)&1u; y+=(sets[b]>>j)&1u;
        if(std::max(x,y)>z) {out|=1u<<j;++z;}
    }
    expect(z==5 && code.count(out),"meet");
    return code.at(out);
}
// Assign each requested label the largest free label no greater than it.
// A greedy failure is a genuine obstruction by the prefix condition.
bool room(int t,int i,const std::vector<int>& right,int mult){
    if(t+static_cast<int>(right.size())*mult!=5) return false;
    Mask left=all;
    auto put=[&left](int id){
        Mask now=sets[id];
        while(now){
            Mask request=now&(~now+1u);
            Mask options=left&((request<<1)-1u);
            if(!options) return false;
            Mask slot=1u<<(31-__builtin_clz(options));
            left^=slot;
            now^=request;
        }
        return true;
    };
    for(int a=0;a<t;++a) if(!put(i))return false;
    for(int v:right) for(int a=0;a<mult;++a) if(!put(v))return false;
    return __builtin_popcount(left)==t-1;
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
    generate(0,4); small=sets.size(); generate(0,5);
    expect(small==10626 && sets.size()-small==42504,"universe");
    std::string raw;
    expect(bool(std::getline(std::cin,raw)),"header");
    line_number=1;
    auto head=parse(raw);
    expect(head.size()==4 && head.at(0)==5 && head.at(1)==5 && head.at(2)>0,"parameters");
    const I scale=head[2], margin=head[3];
    int S=0,D=0;
    for(int i=0;i<int(sets.size());++i){
        if (i<int(small)) S+=bool(sets[i]&15u);
        else D+=!(sets[i]&15u);
    }
    expect(S==5781 && D==15504,"weights");
    int gcd=std::gcd(S,D);
    int P=D/gcd,Q=S/gcd;
    std::vector<Wide> balance(sets.size());
    for(size_t i=0;i<sets.size();++i)balance[i]=Wide(scale)*(i<small?-P:Q);
    std::array<int,5> counts{};
    while(std::getline(std::cin,raw)){
        ++line_number;
        expect(line_number<=10000001,"row limit");
        auto row=parse(raw);
        expect(3<=row.size() && row.size()<=7,"row length");
        const I w=row[0];
        expect(w>0 && row[1]<5,"weight or repeat");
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
            for(int a=1;a<5;++a)ok=ok||room(a,i,right,5-a);
            expect(ok,"repeat scheduling");
        }else expect(room(5-int(right.size()),i,right,1),"scheduling");
    }
    expect(std::cin.eof(),"input error");
    int tight=0;
    for(size_t i=0;i<sets.size();++i){
        bool saturated=(i<small)==bool(sets[i]&15u);
        if(saturated) {expect(balance[i]==0,"saturated coordinate");++tight;}
        else expect(balance[i]>=margin,"residual");
    }
    expect(tight==S+D,"saturation count");
    std::cout << "OK " << line_number-1 << " rows, " << sets.size() << " coordinates, "
              << tight << " saturated. Weight " << P << "/" << Q
              << ", margin at least " << margin << "/" << scale << "/" << Q << ".\n"
              << "Rows with t=0,...,4:";
    for(int i:counts)std::cout << " " << i;
    std::cout << "\n";
}
