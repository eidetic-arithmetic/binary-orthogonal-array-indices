// Exhaustive exclusion for the rank-eight binary array at index 48.
// GNU C++17, nauty 2.9.3.  See rank-eight.tex for proof and reproduction.
#include <bits/stdc++.h>
#include <nauty/nauty.h>
#ifdef NDEBUG
#error "This verifier requires assertions"
#endif
namespace codes {
using std::vector;using std::lexicographical_compare;using std::swap;using std::sort;using std::cerr;using std::endl;using std::ofstream;using std::to_string;
using U=unsigned;
using L=uint64_t;
constexpr int N=17,K=8;
struct Code {
    U b[K]{};
    bool operator<(Code const&x)const{return lexicographical_compare(b,b+K,x.b,x.b+K);}
};
static U pc(U a){return __builtin_popcount(a);}
static U lo(U a){return a&-a;}
static U trailing(U a){return __builtin_ctz(a);}
static U red(U *a,int k){
    int r=0;U piv=0;
    for(int i=0;i<k;++i){
        if(!a[i])continue;
        swap(a[r],a[i]);U p=lo(a[r]);
        for(int j=0;j<k;++j)if(j!=r&&(a[j]&p))a[j]^=a[r];
        ++r;piv|=p;
    }
    for(int j=1;j<r;++j)for(int i=j;i>0 && lo(a[i])<lo(a[i-1]);--i)swap(a[i],a[i-1]);
    return piv;
}
static void permute(Code &c,int k,int n,int* lab){
    assert(k<=K && n<=N);
    U pp=0;
    for(int j=0;j<n;++j){ assert(0<=lab[j] && lab[j]<n); pp|=1u<<lab[j]; }
    assert(pp==((1u<<n)-1));
    for(int i=0;i<k;++i){U x=0;for(int j=0;j<n;++j)x|=((c.b[i]>>lab[j])&1u)<<j;c.b[i]=x;}
    U piv=red(c.b,k);assert(pc(piv)==U(k));(void)piv;
}
static Code canon(Code c,int k,int n,U* words){
    int idx[1<<K],cnt=0;
    U aa[N]={};int rr=0;
    int maxwt=0;
    for(U w=2;w<=U(n);w+=2){
        for(int j=1;j<(1<<k);++j)if(pc(words[j])==w){
            U h=words[j];
            idx[cnt++]=j;
            while(h&&aa[trailing(h)])h^=aa[trailing(h)];
            if(h){aa[trailing(h)]=h;++rr;}
        }
        if(rr==k){maxwt=w;break;}
    }
    assert(maxwt);
    constexpr int sz=N+(1<<K);
    int m=SETWORDSNEEDED(n+cnt),nv=n+cnt;
    static graph g[sz*SETWORDSNEEDED(sz)],cg[sz*SETWORDSNEEDED(sz)];
    int lab[sz],ptn[sz],orbits[sz];
    EMPTYGRAPH(g,m,nv);
    for(int i=0;i<cnt;++i){
        for(U h=words[idx[i]];h;h&=h-1){int j=trailing(h);ADDONEEDGE(g,j,i+n,m);}
    }
    for(int i=0;i<nv;++i){lab[i]=i;ptn[i]=1;}
    ptn[n-1]=ptn[nv-1]=0;
    static DEFAULTOPTIONS_GRAPH(options);
    options.getcanon=TRUE; options.defaultptn=FALSE;
    statsblk stats;
    densenauty(g,lab,ptn,orbits,&options,&stats,m,nv,cg);
    permute(c,k,n,lab);
    return c;
}
static vector<Code> generate(vector<Code> const&cc,int k,int n){
    L ntry=0,ncan=0;
    std::set<Code> seen;

    for(auto c:cc){
        U a[1<<K]={};
        for(int i=1;i<(1<<(k-1));++i)a[i]=a[i-lo(i)]^c.b[trailing(i)];
        U used=0;for(int i=0;i<k-1;++i)used|=lo(c.b[i]);
        U unused=((1u<<(n-1))-1)^used;
        assert(pc(unused)==9);
        L sc[N]={};
        for(int j=1;j<(1<<(k-1));++j){
            L d=L(1)<<(8*(8-pc(a[j])/2));
            for(U h=a[j];h;h&=h-1)sc[trailing(h)]+=d;
        }
        for(U x=unused;x;x=(x-1)&unused){
            if(!(pc(x)&1))continue;
            ++ntry;
            U last=x|(1u<<(n-1));
            c.b[k-1]=last;
            L neu[N]={};
            for(int j=0;j<(1<<(k-1));++j){
                U z=a[j]^last;a[j+(1<<(k-1))]=z;
                L d=L(1)<<(8*(8-pc(z)/2));
                for(U h=z;h;h&=h-1)neu[trailing(h)]+=d;
            }
            bool ok=true;
            for(int j=0;j<n-1;++j)if(sc[j]+neu[j] && sc[j]+neu[j]<neu[n-1]){ok=false;break;}
            if(!ok)continue;
            ++ncan;
            seen.insert(canon(c,k,n,a));
        }
    }
    std::cout<<"n="<<n<<" k="<<k<<" extensions="<<ntry
             <<" minimum="<<ncan<<" representatives="<<seen.size()<<endl;
    return vector<Code>(seen.begin(),seen.end());
}
 } // namespace codes
// Test the second binary digit of the unknown spectral table.
namespace carry {
using namespace std;
using U=unsigned;using L=uint64_t;using H=__uint128_t;
using Bits=bitset<256>;
int tr(H x){return L(x)?__builtin_ctzll(L(x)):64+__builtin_ctzll(L(x>>64));}
U pc(U x){return __builtin_popcount(x);}
int par(H x){return __builtin_parityll(L(x) ^L(x>>64));}
void add(H*p,H x){while(x&&p[tr(x)])x^=p[tr(x)];if(x)p[tr(x)]=x;}
bool contains(H*p,H x){while(x&&p[tr(x)])x^=p[tr(x)];return !x;}
vector<H> kernel(H*p,int n){
    vector<H> ker;
    for(int i=0;i<n;++i)if(!p[i]){
        H x=H(1)<<i;
        for(int j=i-1;j>=0;--j)if(par(p[j]&x))x^=H(1)<<j;
        ker.push_back(x);
    }
    return ker;
}
H mono[256];Bits monocol[93];
void init(){
    int n=0;
    for(U s=0;s<256;++s)if(pc(s)<=3){
        for(U x=s;x<256;x=(x+1)|s){mono[x]|=H(1)<<n;monocol[n].set(x);}
        ++n;
    }
    assert(n==93);
}

long long parity_count=0, cost_count=0, lift_count=0;
bool possible(const unsigned *w,int expected_dimension){
    H pivot[93]={},span[93]={};
    for(int i=0;i<256;++i)add(w[i]<10 ? pivot:span,mono[i]);
    auto ker=kernel(pivot,93);
    const int d=int(ker.size());
    assert(d==expected_dimension && 1<=d && d<=22);
    vector<Bits> base;
    for(auto v:ker){
        Bits pattern;
        for(int i=1;i<256;++i)if(par(v&mono[i])){
            assert(w[i]>=10);
            pattern.set(i);
        }
        base.push_back(pattern);
    }
    Bits p;
    bool pass=false;
    // Gray order visits every nonzero linear combination of the basis.
    for(int j=1;j<(1<<d);++j){
        p^=base[tr(j)];
        ++parity_count;
        int m=0;
        for(size_t i=p._Find_first();i<256;i=p._Find_next(i))m+=w[i]/2-5;
        if(m>36)continue;
        ++cost_count;
        H goal=1;
        for(int k=0;k<93;++k){
            auto count=(p&monocol[k]).count();
            assert(!(count&1));
            if(count&2)goal^=H(1)<<k;
        }
        if(!contains(span,goal))continue;
        pass=true;
        ++lift_count;
    }
    return pass;
}
} // namespace carry
// An extension whose last coordinate is eligible must have a nonzero
// cubic restriction to the shortened code.
namespace scanner {
using codes::Code;

using namespace std;using U=unsigned;using L=uint64_t;
U countbits(U h){return __builtin_popcount(h);}
U trail(L h){return __builtin_ctzll(h);}
U low(U h){return h&-h;}

inline void add(L *pivot,L vec){while(vec && pivot[trail(vec)])vec^=pivot[trail(vec)];if(vec)pivot[trail(vec)]=vec;}
int kernel(L*pivot,L*ker,int len){
    int n=0;
    for(int i=0;i<len;++i)if(!pivot[i]){
        L x=L(1)<<i;
        for(int j=i-1;j>=0;--j)if(__builtin_parityll(pivot[j]&x))x^=L(1)<<j;
        ker[n++]=x;
    }
    return n;
}
L poly3[128],poly2[128];
void init(){
    int n=0,m=0;
    for(U s=0;s<128;++s){
        if(s&&countbits(s)<=3){
            for(U x=s;x<128;x=(x+1)|s)poly3[x]|=L(1)<<n;
            ++n;
        }
        if(countbits(s)<=2){
            for(U x=s;x<128;x=(x+1)|s)poly2[x]|=L(1)<<m;
            ++m;
        }
    }
    assert(n==63&&m==29);
}

vector<Code> screen(const vector<Code>& parents){
    init();
    carry::init();
    L nc=0,n1=0,n2=0,n3=0,n4=0;
    std::set<Code> seen;
    for(auto c:parents){
        U used=0;for(int i=0;i<7;++i)used|=low(c.b[i]);
        U unused=65535^used;assert(countbits(unused)==9);
        U w[256]={},a[256]={},cols[256]={},col[17]={};
        L pivot[64]={},base[64];
        for(int j=1;j<128;++j){
            a[j]=a[j-low(j)]^c.b[trail(j)];
            w[j]=countbits(a[j]);
            if(w[j]<10)add(pivot,poly3[j]);
        }
        int d=kernel(pivot,base,63);
        if(!d)continue;
        assert(d<=34);  // fits d+29
        for(int j=0;j<16;++j){
            for(int i=0;i<7;++i)col[j]|=((c.b[i]>>j)&1)<<i;
            ++cols[col[j]];
        }
        if(*max_element(cols,cols+128)>4||cols[0]>2)continue;
        L row[128]={};for(int j=0;j<128;++j)for(int i=0;i<d;++i)row[j]|=L(__builtin_parityll(base[i]&poly3[j]))<<i;
        L ext[128];for(int j=0;j<128;++j)ext[j]=row[j]|(poly2[j]<<d);
        for(U x=unused;x;x=(x-1)&unused){
            if(!(countbits(x)&1))continue;
            ++nc;
            U last=x|65536;
            U cm[256]={};
            cm[128]=1;
            for(int j=0;j<16;++j)++cm[col[j]|(((x>>j)&1)<<7)];
            bool ok=true;
            for(int j=0;j<16;++j)if(cm[col[j]|(((x>>j)&1)<<7)]+cm[0]>2 && (col[j]|(((x>>j)&1)<<7))){ok=false;break;}
            if(cm[128]+cm[0]>2||!ok)continue;
            ++n1;
            L p2[64]={},k2[64];
            for(int j=0;j<128;++j){
                a[j+128]=a[j]^last;
                w[j+128]=countbits(a[j+128]);
                if(w[j+128]<10)add(p2,ext[j]);
            }
            int e=kernel(p2,k2,d+29);

            if(!e)continue;
            L supp=0;for(int j=0;j<e;++j)supp|=k2[j];
            if(!(supp&((L(1)<<d)-1)))continue;
            ++n2;
            U omitted=65535;
            for(int j=1;j<256;++j){
                L y=(j<128?row[j]:ext[j-128]);
                for(int i=0;i<e;++i)if(__builtin_parityll(y&k2[i])){omitted&=a[j];break;}
            }
            // Choose lexicographically least nonzero column score among all eligible coordinates.
            L sc[17]={};for(int j=1;j<256;++j){
                L score=L(1)<<(8*(8-w[j]/2));
                for(U h=a[j];h;h&=h-1)sc[trail(h)]+=score;
            }
            for(int j=0;j<16;++j)if(sc[j] && !(omitted>>j&1) && sc[j]<sc[16])ok=false;
            if(!ok)continue;
            ++n3;
            c.b[7]=last;

            if(!carry::possible(w,e))continue;
            ++n4;
            seen.insert(codes::canon(c,8,17,a));
        }
    }
    cout<<"eligible-parent extensions="<<nc<<" capped="<<n1
        <<" eligible="<<n2<<" minimum="<<n3<<endl;
    cout<<"nonzero cubics="<<carry::parity_count
        <<" within cost="<<carry::cost_count
        <<" with second digit="<<carry::lift_count<<endl;
    cout<<"extensions admitting a lift="<<n4
        <<" representatives="<<seen.size()<<endl;
    return vector<Code>(seen.begin(),seen.end());
}
} // namespace scanner
// Construct a convenient basis. The final checks verify the chosen
// change of basis directly, so optimizing this choice is optional.
namespace flags {

using namespace std;
using U=unsigned;
using Bits=bitset<256>;

int vecs[256],rows[8];
int top;
template<class F>void build(int k,int pivot,F& f){
    if(k==top){f();return;}
    for(int pivot2=pivot;pivot2>=1<<(top-1-k);pivot2>>=1){
        for(int x=pivot2;x<2*pivot2;++x){
            bool good=true;
            for(int j=0;j<k;++j)if(rows[j]&pivot2)good=false;
            if(!good)break;
            rows[k]=x;
            for(int i=0;i<(1<<k);++i)vecs[i+(1<<k)]=vecs[i]^x;
            build(k+1,pivot2>>1,f);
        }
    }
}
struct Flat{Bits h;array<int,8> basis;};
vector<Flat> ff;
void init(){
    auto get=[](){
        Flat tmp;
        for(int i=0;i<32;++i)tmp.h.set(vecs[i]);
        int n=5,used=0;
        for(int i=0;i<5;++i){tmp.basis[i]=rows[i];used|=1<<(31-__builtin_clz(rows[i]));}
        for(int i=1;i<256;i*=2)if(!(used&i))tmp.basis[n++]=i;
        assert(n==8);ff.push_back(tmp);
    };top=5;build(0,128,get);assert(ff.size()==97155);
}
array<int,8> choose(const codes::Code& code,int &h0){
    int v[256]={};
    const auto &b=code.b;
        Bits high;
        for(int i=1;i<256;++i){
            v[i]=v[i&(i-1)]^b[__builtin_ctz(i)];
            if(__builtin_popcount(v[i])>=10)high.set(i);
        }
        int best=INT_MAX;array<int,8> ans;
        for(auto const& a:ff){
            int count=(high&a.h).count();if(count>3||count*100000>best)continue;
            int values[8]={0},freq[8]={count};
            for(int j=1;j<8;++j){
                values[j]=values[j&(j-1)]^a.basis[5+__builtin_ctz(j)];
                for(size_t i=a.h._Find_first();i<256;i=a.h._Find_next(i))freq[j]+=high.test(i^values[j]);
            }
            for(int s=1;s<8;++s)for(int t=1;t<8;++t)if(t!=s){
                int h1=freq[s],h2=freq[t]+freq[s^t];
                int score=count*100000+100*h1+h2;
                if(score<best){
                    best=score;ans=a.basis;
                    ans[5]=values[s];ans[6]=values[t];
                    for(int u=1;u<8;++u)if(u!=s&&u!=t&&u!=(s^t)){ans[7]=values[u];break;}
                    h0=count;
                }
            }
        }
        assert(best<INT_MAX);

    // Recompute the entire new code. It must be the original subspace.
    for(int &j:ans)j=v[j];
    int vv[256]={};
    for(int i=1;i<256;++i)vv[i]=vv[i&(i-1)]^ans[__builtin_ctz(i)];
    sort(v,v+256);
    sort(vv,vv+256);
    assert(equal(v,v+256,vv)&&adjacent_find(vv,vv+256)==vv+256);
    return ans;
}
} // namespace flags
// Enumerate integral refinements of the 32 projected counts.
namespace refinement {

using namespace std;
using L=uint64_t;
int bits(L x){return __builtin_popcountll(x);}
int tr(L x){return __builtin_ctzll(x);}
struct Plane{
    L p=0,n=0;
    int get(int j)const{return int((p>>j)&1)-int((n>>j)&1);}
    Plane neg()const{return {n,p};}
    Plane operator+(Plane b)const{
        L z=~(p|n),y=~(b.p|b.n);
        return {(p&y)|(b.p&z)|(n&b.n),(n&y)|(b.n&z)|(p&b.p)};
    }
};
struct Solver;
struct Lift{
    int order[48],num=0,rank=0;
    int k=0,N=0;
    int val[48],x[128],s[128],h[128],g[256];
    Plane a[128];

    bool split(Solver& run,int stage,const int*table,int cost,int energy,bool odd);
    bool rec(int i,Solver &run,int cost,int energy,bool odd);
    bool accept(Solver &run,int cost,int energy,bool odd);
};
struct Solver{
    int wt[256],a[256];
    Lift level[9];
    long long trial[9]={},passed[9]={},nodes[9]={},sol[9]={},maxfree[9]={};
    bool run(int *v);
    bool init(int i,int*table,int*high,int q,int fac);
};
bool Lift::split(Solver&run,int stage,const int*table,int cost,int energy,bool odd){
    ++run.trial[stage];k=stage;N=1<<(k-1);num=0;
    for(int i=0;i<N;++i){h[i]=table[i];s[i]=0;}
    assert(accumulate(h,h+N,0)==48);
    for(int t=4;t>=1;--t)for(int j=0;j<N;++j)if(h[j]==t)order[num++]=j;
    int numrows=0;
    for(int i=0;i<N;++i){
        if(run.wt[N+i]>=10)continue;
        Plane row;
        for(int j=0;j<num;++j){
            if(__builtin_parity(order[j]&i))row.n|=L(1)<<j;
            else row.p|=L(1)<<j;
        }
        a[numrows++]=row;
    }
    rank=0;
    // Gauss Jordan over F3, pivot all higher masses first.
    L piv=0;
    for(int j=0;j<num&&rank<numrows;++j){
        int i=rank;
        while(i<numrows&&!a[i].get(j))++i;
        if(i==numrows)continue;
        piv|=L(1)<<j;
        swap(a[i],a[rank]);
        if(a[rank].get(j)<0)a[rank]=a[rank].neg();
        for(i=0;i<numrows;++i)if(i!=rank){
            int d=a[i].get(j);
            if(d)a[i]=a[i]+(d>0?a[rank].neg():a[rank]);
        }
        x[rank]=j;
        if(h[order[j]]==1&&!((a[rank].p|a[rank].n)&~piv))return false;
        ++rank;
    }
    int cnt=rank;
    for(int j=0;j<num;++j)if(!(piv>>j&1))x[cnt++]=j;
    for(int i=0;i<rank;++i){
        a[i].p&=~piv;a[i].n&=~piv;
        if(h[order[x[i]]]==1&&!a[i].p&&!a[i].n)return false;
    }
    run.maxfree[k]=max(run.maxfree[k],(long long)(num-rank));
    return rec(num-1,run,cost,energy,odd);
}
bool Lift::rec(int i,Solver &run,int cost,int energy,bool odd){
    ++run.nodes[k];
    if(i<0)return accept(run,cost,energy,odd);
    int j=x[i],y=order[j];
    if(i>=rank){
        for(int v=-h[y];v<=h[y];v+=2){
            val[j]=s[y]=v;
            if(rec(i-1,run,cost,energy,odd))return true;
        }
    }else{
        int r=0;for(L l=a[i].p;l;l&=l-1)r-=val[tr(l)];
        for(L l=a[i].n;l;l&=l-1)r+=val[tr(l)];
        for(int v=-h[y];v<=h[y];v+=2)if((r-v)%3==0){
            val[j]=s[y]=v;
            if(rec(i-1,run,cost,energy,odd))return true;
        }
    }
    return false;
}
void fwht(int *v,int N){
    for(int l=1;l<N;l*=2)for(int i=0;i<N;i+=l+l)for(int j=i;j<i+l;++j){
        int h=v[j],b=v[j+l];v[j]=h+b;v[j+l]=h-b;
    }
}
bool Lift::accept(Solver &run,int cost,int energy,bool odd){
    ++run.passed[k];int a0[128];copy(s,s+N,a0);fwht(a0,N);
    for(int i=0;i<N;++i){
        if(!a0[i])continue;
        if(run.wt[N+i]<10||abs(a0[i])>40||a0[i]%8)return false;
        int d=a0[i]/8;
        odd=odd||(d&1);
        energy+=d*d;
        cost+=(run.wt[N+i]/2-5)*d*d;
    }
    if(cost>36||3*energy+4*cost>612)return false;
    for(int i=0;i<N;++i){g[i]=(h[i]+s[i])/2;g[i+N]=(h[i]-s[i])/2;}
    ++run.sol[k];
    if(k<8)return run.level[k+1].split(run,k+1,g,cost,energy,odd);
    (void)odd;
    cerr<<"SOLUTION ";for(int i=0;i<2*N;++i)cerr<<g[i]<<" ";cerr<<endl;
    return true;
}
bool Solver::init(int i,int*table,int*high,int q,int fac){
    if(i==q){
        int h[32];copy(table,table+32,h);fwht(h,32);int en=0,co=0;bool any=false;
        for(int j=0;j<32;++j){
            if(h[j]<0||h[j]%4)return false;
            assert(h[j]<=16);
            h[j]/=4;
            if(j){en+=table[j]*table[j];co+=(wt[j]/2-5)*table[j]*table[j];any=any||(table[j]&1);}
        }
        return level[6].split(*this,6,h,co,en,any);
    }
    for(int u=fac;u<=4;u+=2){
        table[high[i]]=u;
        if(init(i+1,table,high,q,-4))return true;
    }
    return false;
}
bool Solver::run(int *v){
    int high[32],q=0;
    a[0]=wt[0]=0;
    for(int j=1;j<256;++j){
        a[j]=a[j&(j-1)]^v[tr(j)];
        wt[j]=bits(a[j]);
        if(j<32&&wt[j]>=10)high[q++]=j;
    }
    assert(1<=q && q<=3);
    // On a five-space the parity is RM(3,5); nonzero would require at least four points.
    int d[32]={6};
    return init(0,d,high,q,0);
}
} // namespace refinement

int main(int argc, char** argv){
    if(argc>2) return 1;
    std::vector<codes::Code> cc(1);
    for(int k=1;k<=7;++k)cc=codes::generate(cc,k,k+9);
    auto remaining=scanner::screen(cc);
    flags::init();
    long long totals[9][3]={},maxfree[9]={};
    int profiles[4]={},seen=0;
    std::ofstream flag_dump;
    if(argc==2){ flag_dump.open(argv[1]); if(!flag_dump) return 1; }
    for(const auto &code:remaining){
        int count=0;
        auto basis=flags::choose(code,count);
        assert(1<=count && count<=3);
        ++profiles[count];
        if(argc==2){
            for(int j=0;j<8;++j)flag_dump<<basis[j]<<(j==7?'\n':' ');
        }
        refinement::Solver solver;
        if(solver.run(basis.data())){
            std::cerr<<"Surviving code "<<seen+1<<std::endl;
            return 2;
        }
        ++seen;
        for(int i=6;i<=8;++i){
            totals[i][0]+=solver.trial[i];
            totals[i][1]+=solver.passed[i];
            totals[i][2]+=solver.sol[i];
            maxfree[i]=std::max(maxfree[i],solver.maxfree[i]);
        }
    }
    std::cout<<"initial high counts (one, two, three)="
             <<profiles[1]<<","<<profiles[2]<<","<<profiles[3]<<std::endl;
    for(int k=6;k<=8;++k){
        std::cout<<"k="<<k<<" input="<<totals[k][0]
                 <<" mod3="<<totals[k][1]<<" kept="<<totals[k][2]
                 <<" maxfree="<<maxfree[k]<<std::endl;
    }
    if(argc==2){ flag_dump.close(); if(!flag_dump) return 1; }
    assert(seen==1415 && seen==int(remaining.size()) && totals[8][2]==0);
    std::cout<<"No remaining rank-eight tables."<<std::endl;
}
