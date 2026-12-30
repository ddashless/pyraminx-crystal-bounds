// chk chainfile i tries : checks every value of link i. Claim: a position whose stage i part is x needs at most V_i(x) moves.
// Shown by one of: (1) depth(x) + max V_(i+1) <= V_i(x); (2) a turn to x' with V_i(x') + cost <= V_i(x) (V falls, so no circle);
// (3) solutions w_1.. of x such that for every state y of stage i+1 some w has |w| + V_(i+1)(state after w) <= V_i(x).
// (4) for values lowered later (marked by ck/H_*, a hint only): one of a long list of words (ck/rich_*) leads to x' with V_i(x') + length <= V_i(x).
// The last stage may also come with claims: V(x) >= depth, or (2), or (4).
// V_i comes from a file and is not trusted. V_(i+1) must have passed before (its file is ck/OK_*), the last stage uses depths computed here.
#include "lay.h"
#include <immintrin.h>
using namespace ck;
static const int NT=4;
template<class X>X*big(u64 n){void*p=mmap(0,n*sizeof(X)+64,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);if(p==MAP_FAILED){perror("mmap");abort();}madvise(p,n*sizeof(X),MADV_HUGEPAGE);return(X*)p;}
template<class F>void par(u64 n,u64 z,F f){atomic<u64> nx{0};vector<thread> t;for(int i=0;i<NT;i++)t.emplace_back([&,i]{for(;;){u64 a=nx.fetch_add(z);if(a>=n)break;f(a,min(n,a+z),i);}});for(auto&x:t)x.join();}
static u8*rd(const string&fn,u64 N,int&base){FILE*f=fopen(fn.c_str(),"rb");u64 h[2];if(!f||fread(h,8,2,f)!=2||h[0]!=N){printf("bad file %s\n",fn.c_str());exit(1);}base=h[1];u8*d=big<u8>(N);for(u64 i=0;i<N;){u64 n=fread(d+i,1,min<u64>(N-i,1<<28),f);if(!n)exit(1);i+=n;}fclose(f);return d;}
static void wr(const string&fn,const u8*d,u64 N,int base){FILE*f=fopen((fn+".t").c_str(),"wb");u64 h[2]={N,(u64)base};fwrite(h,8,2,f);for(u64 i=0;i<N;){u64 n=fwrite(d+i,1,min<u64>(N-i,1<<28),f);if(!n)exit(1);i+=n;}fclose(f);rename((fn+".t").c_str(),fn.c_str());}
// fifth turns: a move counts 1 if it is a 72 degree turn (or its inverse), 2 if it is the square of one; found from the moves themselves
static const vector<int>&TC(){static const vector<int> c=[]{auto&p=MM().p;vector<int> r(48);for(int f=0;f<12;f++){const Perm&a=p[4*f];Perm x=a;const int k[4]={1,2,2,1};for(int e=0;e<4;e++){if(p[4*f+e]!=x){printf("move order\n");exit(1);}r[4*f+e]=k[e];x=then(x,a);}for(int j=0;j<120;j++)if(x[j]!=j){printf("not a fifth turn\n");exit(1);}}return r;}();return c;}
static string nm(const char*p,u64 S){char b[60];sprintf(b,"ck/%s_%013lx",p,S);return b;}
struct Stage{Lay L;vector<Perm> g;vector<int> w;int G=0;vector<vector<u32>> tab;u8*d=0;int mx=0;u64 cnt=0;vector<u64> hist;
  Stage(const vector<u64>&C,int i):L(C[i],C[i+1]){vector<Lay> up;for(int j=0;j<i;j++)up.emplace_back(C[j],C[j+1]);
    auto add=[&](const Perm&p,int c){g.push_back(p);w.push_back(c);};
    // generators: words over the 48 turns, read from a list; each must keep every piece finished so far (all its stickers)
    char fn[60];sprintf(fn,"ck/gen_%013lx.txt",C[i]);ifstream f(fn);string l;while(getline(f,l)){istringstream s(l);Perm p;iota(p.begin(),p.end(),0);int x,n=0;while(s>>x){p=then(p,MM().p.at(x));n+=TC().at(x);}if(!n)continue;
      for(int j=0;j<120;j++)if((C[i]>>piece(j)&1)&&p[j]!=j){printf("a generator moves a finished piece\n");exit(1);}for(auto&u:up)if(u.index(p)!=u.start){printf("a generator leaves the group\n");exit(1);}add(p,n);}
    {set<Perm> h(g.begin(),g.end());for(auto&p:g){Perm q;for(int j=0;j<120;j++)q[p[j]]=j;if(!h.count(q)){printf("inverse missing\n");exit(1);}}}
    G=g.size();int K=L.ch.size();tab.resize(K+1);
    for(int c=0;c<K;c++){auto&q=L.ch[c];tab[c].resize((size_t)q.n*G);par(G,1,[&](u64 a,u64 b,int){for(u64 m=a;m<b;m++)for(u32 v=0;v<q.n;v++){long r=0;for(size_t j=0;j<q.pt.size();j++){int x=L.spot(q.pt[j],g[m][q.tup[v][j]]);int z=-1;auto&vv=q.val[j];z=lower_bound(vv.begin(),vv.end(),x)-vv.begin();if(z>=(int)vv.size()||vv[z]!=x){printf("piece leaves its places\n");exit(1);}r+=z*(long)q.mul[j];}if(q.rk[r]<0)abort();tab[c][(size_t)v*G+m]=q.rk[r]*L.mul[c];}});}
    printf("stage %013lx to %013lx: numbers %llu turns and detours %d\n",C[i],C[i+1],(unsigned long long)L.N,G);}
  void nbr(u64 x,u32*__restrict y)const{int K=L.ch.size();memset(y,0,4*G);for(int c=0;c<K;c++){u64 v=x/L.mul[c]%L.ch[c].n;const u32*__restrict t=&tab[c][v*G];for(int m=0;m<G;m++)y[m]+=t[m];}}
  void bfs(){d=big<u8>(L.N);memset(d,255,L.N);d[L.start]=0;int last=0;for(int a=0;a<=last;a++){atomic<u64> n{0};atomic<int> la{last};
      par(L.N,1<<16,[&](u64 p,u64 q,int){vector<u32> y(G*8);u64 xs[8];int k=0;u64 c=0;int l=0;auto fl=[&]{for(int i=0;i<k;i++)for(int m=0;m<G;m++){u8*z=d+y[i*G+m];u8 t=a+w[m],o=__atomic_load_n(z,__ATOMIC_RELAXED);while(t<o){if(__atomic_compare_exchange_n(z,&o,t,true,__ATOMIC_RELAXED,__ATOMIC_RELAXED)){l=max(l,(int)t);break;}}}k=0;};
        for(u64 x=p;x<q;x++){if(d[x]!=a)continue;c++;xs[k]=x;nbr(x,&y[k*G]);for(int m=0;m<G;m++)_mm_prefetch((const char*)d+y[k*G+m],_MM_HINT_T0);if(++k==8)fl();}fl();n+=c;int o=la;while(l>o&&!la.compare_exchange_weak(o,l));});
      last=la;hist.push_back(n);cnt+=n;if(n)mx=a;}}
};

// words of the long list, checked to keep every finished piece, with their inverses, shortest first
struct Rich{vector<Perm> g;vector<int> w;Rich(const vector<u64>&C,int i){char fn[60];sprintf(fn,"ck/rich_%013lx.txt",C[i]);map<Perm,int> a;ifstream f(fn);string l;while(getline(f,l)){istringstream s(l);Perm p,q;iota(p.begin(),p.end(),0);int x,n=0;while(s>>x){p=then(p,MM().p.at(x));n+=TC().at(x);}if(!n)continue;
    for(int j=0;j<120;j++){q[p[j]]=j;if((C[i]>>piece(j)&1)&&p[j]!=j){printf("a word moves a finished piece\n");exit(1);}}for(auto&z:{p,q}){auto it=a.find(z);if(it==a.end()||it->second>n)a[z]=n;}}
  vector<pair<int,const Perm*>> o;for(auto&z:a)o.push_back({z.second,&z.first});stable_sort(o.begin(),o.end(),[](auto&a,auto&b){return a.first<b.first;});for(auto&z:o){w.push_back(z.first);g.push_back(*z.second);}printf("long list: %zu words\n",g.size());}};
// removes from R the states shown by the long list
static void richpass(const vector<u64>&C,int i,const Lay&L,const u8*V,const u8*H,vector<u32>&R,vector<u32>&no){Rich Q(C,i);int K=L.ch.size();vector<array<u32,120>> vi;for(auto&q:L.ch)for(size_t j=0;j<q.pt.size();j++){array<u32,120> t;t.fill(~0u);for(size_t z=0;z<q.val[j].size();z++)t[q.val[j][z]]=z*q.mul[j];vi.push_back(t);}
  int mn=255;for(u64 x=0;x<L.N;x++)mn=min<int>(mn,V[x]);vector<vector<u32>> rs(NT),nn(NT);atomic<u64> tr{0};
  par(R.size(),256,[&](u64 p,u64 q,int id){u64 n=0;for(u64 e=p;e<q;e++){u32 x=R[e];if(H[x]==255||V[x]>=H[x]){rs[id].push_back(x);continue;}u8 l[16];int k=0;for(int c=0;c<K;c++){auto&u=L.ch[c].tup[x/L.mul[c]%L.ch[c].n];for(size_t j=0;j<L.ch[c].pt.size();j++)l[k++]=u[j];}
      bool ok=false;for(size_t m=0;m<Q.g.size()&&!ok;m++){if(Q.w[m]+mn>V[x])break;n++;const Perm&g=Q.g[m];u64 y=0;int k=0;for(int c=0;c<K;c++){u32 r=0;for(size_t j=0;j<L.ch[c].pt.size();j++,k++){u32 z=vi[k][g[l[k]]];if(z==~0u)abort();r+=z;}int rk=L.ch[c].rk[r];if(rk<0)abort();y+=rk*L.mul[c];}ok=V[y]!=255&&V[y]+Q.w[m]<=V[x];}
      (ok?nn:rs)[id].push_back(x);}tr+=n;});
  u64 a=R.size();R.clear();for(auto&r:rs)R.insert(R.end(),r.begin(),r.end());no.clear();for(auto&r:nn)no.insert(no.end(),r.begin(),r.end());printf("long list: shown %zu of %llu, tries %.3g\n",no.size(),(unsigned long long)a,(double)tr);}
struct Y{u8 l[10];};
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  vector<u64> C;{ifstream f(v[1]);string s;while(f>>s)C.push_back(strtoul(s.c_str(),0,16));}int i=atoi(v[2]),lim=atoi(v[3]);int n=C.size();
  if(i==n-2&&!access(nm("V",C[i]).c_str(),R_OK)){Stage A(C,i);A.bfs();int b0,b1;u8*V=rd(nm("V",C[i]),A.L.N,b0),*H=rd(nm("H",C[i]),A.L.N,b1);if(b0||b1){printf("base\n");return 1;}int G=A.G;vector<vector<u32>> r(NT);
    par(A.L.N,1<<14,[&](u64 p,u64 q,int id){vector<u32> y(G);for(u64 x=p;x<q;x++){if(A.d[x]==255){if(V[x]!=255){printf("claim for no state\n");exit(1);}continue;}if(V[x]==255){printf("no claim\n");exit(1);}if(A.d[x]<=V[x])continue;A.nbr(x,y.data());bool ok=false;for(int m=0;m<G&&!ok;m++)ok=V[y[m]]!=255&&V[y[m]]+A.w[m]<=V[x];if(!ok)r[id].push_back(x);}});
    vector<u32> R,no;for(auto&z:r)R.insert(R.end(),z.begin(),z.end());printf("depths to %d, claims left for the long list %zu, time %.0f\n",A.mx,R.size(),el());richpass(C,i,A.L,V,H,R,no);if(R.size()){printf("NOT SHOWN %zu\n",R.size());return 1;}
    int hi=0;for(u64 x=0;x<A.L.N;x++)if(A.d[x]!=255)hi=max<int>(hi,V[x]);wr(nm("OK",C[i]),V,A.L.N,0);printf("CHECKED last %013lx states %llu V max %d time %.0f\n",C[i],(unsigned long long)A.cnt,hi,el());return 0;}
  if(i==n-2){Stage A(C,i);A.bfs();wr(nm("OK",C[i]),A.d,A.L.N,0);printf("CHECKED last %013lx states %llu max %d time %.0f\n",C[i],(unsigned long long)A.cnt,A.mx,el());return 0;}
  Stage A(C,i);A.bfs();printf("states %llu deepest %d time %.0f\n",(unsigned long long)A.cnt,A.mx,el());
  if(!strcmp(v[3],"plain")){printf("CHECKED plain %013lx %013lx states %llu max %d\n",C[i],C[i+1],(unsigned long long)A.cnt,A.mx);return 0;}
  Lay B(C[i+1],C[i+2]);int bm,ba;u8*VM=rd(nm("OK",C[i+1]),B.N,bm),*V=rd(nm("V",C[i]),A.L.N,ba);int G=A.G;const u8*d=A.d;
  // all turns and detours of the next stage must keep this stage solved (its group is what is left)
  for(u64 z:C)if(z!=C[i]&&(C[i]&~z)&&(z&~C[i])){printf("chain not nested\n");return 1;}if(C[i]&~C[i+1]||C[n-1]!=(1ull<<50)-1||C[0]!=1ull<<19){printf("bad chain\n");return 1;}
  vector<u64> hm(256);for(u64 y=0;y<B.N;y++)hm[VM[y]]++;int mm=0;for(int t=0;t<255;t++)if(hm[t])mm=t;
  int lo=999,hi=0;for(u64 x=0;x<A.L.N;x++)if(d[x]!=255){if(V[x]==255){printf("no claim for a state\n");return 1;}lo=min<int>(lo,V[x]);hi=max<int>(hi,V[x]);}
  u8*pv=big<u8>(A.L.N/8+1); // shown by a search in an earlier round; stays true, since V_(i+1) is fixed and V_i only rises
  vector<u32> rich;vector<u8> all;for(int round=0;;round++){if(round==1&&rich.size())all.assign(A.L.N,254); // after a raised value, try the long list again on what is left
  vector<vector<u32>> rest(NT);atomic<u64> e1{0},e2{0};
  par(A.L.N,1<<14,[&](u64 p,u64 q,int id){vector<u32> y(G);u64 a1=0,a2=0;for(u64 x=p;x<q;x++){if(d[x]==255)continue;int T=ba+V[x]-bm;if(d[x]+mm<=T||pv[x>>3]>>(x&7)&1){a1++;continue;}A.nbr(x,y.data());bool ok=false;for(int m=0;m<G;m++)_mm_prefetch((const char*)V+y[m],_MM_HINT_T0);for(int m=0;m<G&&!ok;m++)ok=V[y[m]]!=255&&V[y[m]]+A.w[m]<=V[x];if(ok)a2++;else rest[id].push_back(x);}e1+=a1;e2+=a2;});
  vector<u32> R;for(auto&r:rest)R.insert(R.end(),r.begin(),r.end());if(round==0&&!access(nm("H",C[i]).c_str(),R_OK)){int bh;u8*H=rd(nm("H",C[i]),A.L.N,bh);if(bh!=ba){printf("base\n");return 1;}vector<u32> no;richpass(C,i,A.L,V,H,R,no);rich.swap(no);munmap(H,A.L.N+64);printf("time %.0f\n",el());}
  else if(rich.size()&&round){richpass(C,i,A.L,V,all.data(),R,rich);printf("time %.0f\n",el());}int tm=mm;vector<u64> ht(256);for(u32 x:R){int t=ba+V[x]-bm-d[x];if(t<0){printf("claim below depth\n");return 1;}tm=min(tm,t);ht[t]++;}
  u64 nl=0;for(int t=tm+1;t<=mm;t++)nl+=hm[t];printf("round %d: plain %llu by a neighbour %llu to search %zu, hard states of the next stage %llu, time %.0f\n",round,(unsigned long long)e1,(unsigned long long)e2,R.size(),(unsigned long long)nl,el());
  if(nl>260000000){printf("list too long\n");return 1;}
  // list of next-stage states, highest values first
  vector<Y> Ls(nl);{vector<atomic<u64>> at(256);u64 s=0;for(int t=mm;t>tm;t--){at[t]=s;s+=hm[t];}
    par(B.N,1<<16,[&](u64 p,u64 q,int){for(u64 y=p;y<q;y++){int t=VM[y];if(t==255||t<=tm)continue;Y z{};int k=0;for(size_t e=0;e<B.ch.size();e++){auto&u=B.ch[e].tup[y/B.mul[e]%B.ch[e].n];for(size_t j=0;j<B.ch[e].pt.size();j++)z.l[k++]=u[j];}Ls[at[t]++]=z;}});}
  vector<u64> pre(257);for(int t=mm;t>tm;t--)pre[t]=pre[t+1]+hm[t]; // pre[t]: number with value >= t
  if(B.k>10)return 1;int K=B.ch.size();
  vector<vector<array<int,120>>> pz(K);for(int e=0;e<K;e++)for(auto&vv:B.ch[e].val){array<int,120> t;t.fill(-1);for(size_t z=0;z<vv.size();z++)t[vv[z]]=z;pz[e].push_back(t);}
  atomic<u64> tb0{0},tw{0},ts{0},nd{0},sv{0};
  struct HL{vector<u32> in;vector<u64> of;};map<int,HL> hl;const u32 nin=B.ch.back().n;const u32 nout=B.N/nin;if(B.mul.back()!=1)return 1;
  // one bit per state of the next stage: value above t (or unreached)
  const u64 rw=(nin+31)/32+1;map<int,vector<u32>> bt;auto bits=[&](int t){auto&b=bt[t];if(!b.empty())return;b.assign(rw*nout,0);par(nout,16,[&](u64 a,u64 z,int){for(u64 r=a;r<z;r++)for(u32 v=0;v<nin;v++)if(VM[r*nin+v]>t)b[r*rw+v/32]|=1u<<(v%32);});};
  if(nl>1000000&&hl.empty())for(int t=tm;t<mm;t++)if(ht[t]&&pre[t+1]>1000000){HL&h=hl[t];h.in.reserve(pre[t+1]);h.of.assign(nout+1,0);for(u32 r=0;r<nout;r++){for(u32 v=0;v<nin;v++){u8 q=VM[(u64)r*nin+v];if(q!=255&&q>t)h.in.push_back(v);}h.of[r+1]=h.in.size();}if(h.in.size()!=pre[t+1]){printf("row list\n");return 1;}for(int e=0;e<3;e++)if(t-e>=0)bits(t-e);printf("row list %d: %zu in %u rows\n",t,h.in.size(),nout);}
  atomic<u64> walks{0},work{0};vector<vector<u32>> fail(NT);atomic<u64> dn{0};mutex mu;double lp=el();
  par(R.size(),R.size()>4096?64:1,[&](u64 p,u64 q,int id){mt19937_64 rg(p*1000003+17+round);vector<u32> y(G);vector<int> gd;vector<Perm> seen;vector<Y> cur,nx;u64 wk=0,wn=0;
    auto walk=[&](u64 x,int r,Perm&o)->bool{int ms[120],k=0;while(r>0){A.nbr(x,y.data());for(int m=0;m<G;m++)_mm_prefetch((const char*)d+y[m],_MM_HINT_T0);gd.clear();for(int m=0;m<G;m++)if(A.w[m]<=r&&d[y[m]]<=r-A.w[m])gd.push_back(m);if(gd.empty())return false;int m=gd[rg()%gd.size()];ms[k++]=m;r-=A.w[m];x=y[m];}
      if(d[x])return false;iota(o.begin(),o.end(),0);for(int j=0;j<k;j++)o=then(o,A.g[ms[j]]);return true;};
    for(u64 s=p;s<q;s++){u32 x=R[s];int T=ba+V[x]-bm,a=d[x];Perm w1,inv;if(!walk(x,a,w1)){printf("no way down\n");exit(1);}for(int j=0;j<120;j++)inv[w1[j]]=j;seen.assign(1,w1);
      const Y*src=Ls.data();u64 m=pre[T-a+1];bool ok=m==0;
      // long lists: test several shortest solutions row by row first. With the outer pieces fixed, a word moves a whole row to one row and permutes it.
      if(m>1000000&&hl.count(T-a)){double q0=el();const auto&H=hl.at(T-a);vector<array<vector<u32>,2>> pm;vector<int> pt;for(int j=1;j<120&&pm.size()<8;j++){Perm w;const int e=j<30?0:j<80?1:2;if(T-a-e>=0){if(!walk(x,a+e,w)||find(seen.begin(),seen.end(),w)!=seen.end())continue;seen.push_back(w);wk++;}else continue;Perm u=then(inv,w);array<vector<u32>,2> q;q[0].resize(nout);
            vector<vector<u32>> cp(K);for(int e=0;e<K;e++){auto&ch=B.ch[e];cp[e].resize(ch.n);for(u32 v=0;v<ch.n;v++){long o=0;for(size_t j=0;j<ch.pt.size();j++){int l=u[ch.tup[v][j]];int z=pz[e][j][l];if(z<0){printf("not in the next group\n");exit(1);}o+=z*(long)ch.mul[j];}if(ch.rk[o]<0)abort();cp[e][v]=ch.rk[o];}}
            for(u32 r=0;r<nout;r++){u64 y=(u64)r*nin,z=0;for(int e=0;e+1<K;e++)z+=cp[e][y/B.mul[e]%B.ch[e].n]*B.mul[e];q[0][r]=z/nin;}q[1]=cp[K-1];pm.push_back(q);pt.push_back(T-a-e);}
        double q1=el();tb0+=(q1-q0)*1e6;nd++;if(!pm.empty()){nx.clear();vector<u32> bu(nin+16);for(u32 r=0;r<nout;r++){const u32*p=&H.in[H.of[r]];u32 n=H.of[r+1]-H.of[r];wn+=n;for(size_t g=0;g<pm.size();g++){auto&q=pm[g];const int t=pt[g];const u32*R=bt.at(t).data()+(u64)q[0][r]*rw;const u32*c=q[1].data();u32 k=0,i=0;
                const __m512i one=_mm512_set1_epi32(1),lo=_mm512_set1_epi32(31);for(;i+16<=n;i+=16){__m512i v=_mm512_loadu_si512(p+i),y=_mm512_i32gather_epi32(v,c,4),h=_mm512_i32gather_epi32(_mm512_srli_epi32(y,5),R,4);__mmask16 g2=_mm512_test_epi32_mask(h,_mm512_sllv_epi32(one,_mm512_and_si512(y,lo)));_mm512_mask_compressstoreu_epi32(&bu[k],g2,v);k+=__builtin_popcount(g2);}
                for(;i<n;i++){u32 v=p[i],y=c[v];u32 h=R[y/32]>>(y%32)&1;bu[k]=v;k+=h;}n=k;p=bu.data();if(!n)break;}
              for(u32 i=0;i<n;i++){u64 y=(u64)r*nin+p[i];Y z{};int k=0;for(int e=0;e<K;e++){auto&tt=B.ch[e].tup[y/B.mul[e]%B.ch[e].n];for(size_t j=0;j<B.ch[e].pt.size();j++)z.l[k++]=tt[j];}nx.push_back(z);}}
          cur.swap(nx);src=cur.data();m=cur.size();ok=m==0;tw+=(el()-q1)*1e6;sv+=m;}}
      for(int tr=1;tr<=20*lim&&!ok;tr++){int e=tr<8&&a?0:rg()%(min(tr>lim?7:4,1+tr/8)+1);Perm w;if(a+e==0||!walk(x,a+e,w))continue;if(find(seen.begin(),seen.end(),w)!=seen.end())continue;seen.push_back(w);wk++;
        int t=T-a-e;if(t<0)continue;if(t>=mm){ok=true;break;}Perm u=then(inv,w); // state after w1 -> state after w
        u32 tb[16][120];int k=0;for(int e=0;e<K;e++)for(size_t j=0;j<B.ch[e].pt.size();j++,k++){auto&vv=B.ch[e].val[j];for(size_t z=0;z<vv.size();z++){int l=B.spot(B.ch[e].pt[j],u[vv[z]]);auto it=lower_bound(vv.begin(),vv.end(),l);if(it==vv.end()||*it!=l){printf("not in the next group\n");exit(1);}tb[k][vv[z]]=(it-vv.begin())*B.ch[e].mul[j];}}
        nx.clear();wn+=m;u32 ix[64];for(u64 f=0;f<m;f+=64){u64 g=min(m,f+64);for(u64 h=f;h<g;h++){const Y&z=src[h];u32 r=0;int k=0;for(int e=0;e<K;e++){u32 o=0;for(size_t j=0;j<B.ch[e].pt.size();j++,k++)o+=tb[k][z.l[k]];int rk=B.ch[e].rk[o];if(rk<0){printf("bad state\n");exit(1);}r+=rk*(u32)B.mul[e];}ix[h-f]=r;_mm_prefetch((const char*)VM+r,_MM_HINT_T0);}
          for(u64 h=f;h<g;h++){int t3=VM[ix[h-f]];if(t3==255){printf("unreached state\n");exit(1);}if(t3>t)nx.push_back(src[h]);}}
        cur.swap(nx);src=cur.data();m=cur.size();ok=m==0;}
      if(!ok)fail[id].push_back(x);else __atomic_fetch_or(pv+(x>>3),(u8)(1<<(x&7)),__ATOMIC_RELAXED);}
    walks+=wk;work+=wn;u64 z=dn+=q-p;if(el()-lp>120){lock_guard<mutex> g(mu);if(el()-lp>120){lp=el();printf("  %llu of %zu, time %.0f; long ones %llu: words %.0f s, rows %.0f s, left over %llu\n",(unsigned long long)z,R.size(),lp,(unsigned long long)nd,tb0*1e-6,tw*1e-6,(unsigned long long)sv);}}});
  u64 nf=0;for(auto&f:fail)for(u32 x:f){V[x]++;nf++;}
  printf("searched %zu solutions %.1f each, not shown %llu, time %.0f\n",R.size(),(double)walks/max<size_t>(1,R.size()),(unsigned long long)nf,el());
  if(!nf)break;if(round>12){printf("too many rounds\n");return 1;}}
  hi=0;for(u64 x=0;x<A.L.N;x++)if(d[x]!=255)hi=max<int>(hi,V[x]);
  wr(nm("OK",C[i]),V,A.L.N,ba);printf("CHECKED %013lx %013lx states %llu V %d..%d time %.0f\n",C[i],C[i+1],(unsigned long long)A.cnt,ba+lo,ba+hi,el());}
