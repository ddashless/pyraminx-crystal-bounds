// Stage F -> F2: every position fixes the pieces of mask F; bring the pieces of F2 \ F home. Generators are words that keep F in place.
#pragma once
#include "geo.h"
#include <sys/mman.h>
#include <unistd.h>
static Geo G; static const int NT=getenv("NT")?atoi(getenv("NT")):4;
inline int cw(int m){return m%4==0||m%4==3?1:2;} // fifth turns: 72 degrees costs 1, 144 costs 2
static vector<int> WT=[]{vector<int> w;for(int m=0;m<48;m++)w.push_back(cw(m));return w;}();static vector<vector<u8>> WORD=[]{vector<vector<u8>> w;for(int m=0;m<48;m++)w.push_back({(u8)m});return w;}();
static const u64 ALL=(1ull<<50)-1, CM=(1ull<<20)-1;
struct Coord{int type;int t;int n;vector<int> val;array<int,120> pos;int start;vector<Coord> sub;vector<array<u8,12>> tup;vector<int> rk;
  template<class T>void act(const Pm&p,T*out)const{
    if(!sub.empty()){int k=sub.size();int a[12][60];for(int j=0;j<k;j++)sub[j].act(p,a[j]);for(int v=0;v<n;v++){int r=0;for(int j=0;j<k;j++)r=r*sub[j].n+a[j][tup[v][j]];out[v]=rk[r];}}
    else for(int v=0;v<n;v++)out[v]=pos[p[val[v]]];}
};
static Coord mergeC(const vector<Coord>&sub){Coord q;q.type=sub[0].type;q.t=-1;q.sub=sub;int k=sub.size();long raw=1;for(auto&x:sub)raw*=x.n;assert(raw<(1l<<31)&&k<=12);q.rk.assign(raw,-1);
  array<u8,12> t{};long r=0;function<void(int)> rec=[&](int j){if(j==k){q.rk[r]=q.tup.size();q.tup.push_back(t);return;}
    for(int v=0;v<sub[j].n;v++){int x=sub[j].val[v];bool bad=false;for(int i=0;i<j;i++)if(pc(sub[i].val[t[i]])==pc(x))bad=true;if(bad)continue;t[j]=v;long r0=r;r=r*sub[j].n+v;rec(j+1);r=r0;}};rec(0);
  q.n=q.tup.size();long s=0;for(auto&x:sub)s=s*x.n+x.start;q.start=q.rk[s];return q;}
// Generators for F: single turns that keep F, then macros from mac/, shortest first, at most CAP.
static vector<int> gens(u64 F,u64 F2,double states){ // F2 only decides which macros are worth keeping
  vector<int> r;for(int m=0;m<48;m++){bool ok=true;for(int i=0;i<120;i++)if((F>>pc(i)&1)&&G.mv[m][i]!=i)ok=false;if(ok)r.push_back(m);}
  int cap=getenv("CAP")?atoi(getenv("CAP")):200;if(getenv("WORK"))cap=min(getenv("MAXG")?atof(getenv("MAXG")):3000.,max(100.,atof(getenv("WORK"))/states));char fn[99];sprintf(fn,"mac/%013lx.txt",F);
  if((int)r.size()>=cap)return r;
  if(access(fn,R_OK)){char cmd[199];int r=50-__builtin_popcountll(F);sprintf(cmd,"./macgen %013lx %d >/dev/null 2>&1",F,r>=42?4:r>=36?5:r>=31?6:r>=26?7:getenv("ML")?atoi(getenv("ML")):8);if(system(cmd)){fprintf(stderr,"macgen failed\n");abort();}}
  ifstream f(fn);string l;struct Z{int l,n;vector<u8> w;Pm p;};vector<Z> z;
  while(getline(f,l)){istringstream is(l);vector<u8> w;int x;while(is>>x)w.push_back(x);Pm p;iota(p.begin(),p.end(),0);for(u8 m:w)p=Geo::mul(G.mv[m],p);int n=0;for(int i=0;i<120;i++){if(p[i]!=i&&(F>>pc(i)&1)){fprintf(stderr,"bad macro\n");abort();}}
    for(int i=0;i<60;i+=3)n+=p[i]!=i;for(int i=60;i<120;i+=2)n+=p[i]!=i;{int L=0;for(u8 m:w)L+=cw(m);z.push_back({L,n,w,p});}}
  {map<Pm,size_t> a;for(size_t i=0;i<z.size();i++)a[z[i].p]=i; // a word and its inverse get the same, lighter word
    for(auto&q:z){Pm v;for(int i=0;i<120;i++)v[q.p[i]]=i;auto it=a.find(v);if(it==a.end()||z[it->second].l>=q.l)continue;auto&o=z[it->second];q.l=o.l;q.w.clear();for(int j=(int)o.w.size()-1;j>=0;j--)q.w.push_back(G.inv[o.w[j]]);}}
  stable_sort(z.begin(),z.end(),[](const Z&a,const Z&b){return a.l!=b.l?a.l<b.l:a.n<b.n;});
  auto pinv=[](const Pm&p){Pm r;for(int i=0;i<120;i++)r[p[i]]=i;return r;};map<Pm,size_t> at;for(size_t i=0;i<z.size();i++)at[z[i].p]=i;
  bool wc=(F2&~F&CM)!=0,we=(F2&~F&~CM)!=0;auto mc=[&](const Pm&p){for(int i=0;i<60;i++)if(p[i]!=i)return true;return false;};auto me=[&](const Pm&p){for(int i=60;i<120;i++)if(p[i]!=i)return true;return false;};
  vector<Z> z1,z2;for(auto&q:z){bool a=wc&&mc(q.p),b=we&&me(q.p);if(a)z1.push_back(q);else if(b)z2.push_back(q);}
  size_t room=cap-r.size(),n2=min(z2.size(),wc?room/2:room),n1=min(z1.size(),room-n2);n2=min(z2.size(),room-n1);z1.resize(n1);z2.resize(n2);vector<Z> all;all.swap(z);z=z1;z.insert(z.end(),z2.begin(),z2.end());
  // the short macros may leave a piece stuck in part of the free places: add the first macros that join such parts
  {vector<int> u(120);iota(u.begin(),u.end(),0);function<int(int)> f=[&](int x){return u[x]==x?x:u[x]=f(u[x]);};auto add=[&](const Pm&p){bool j=false;for(int i=0;i<120;i++)if(f(i)!=f(p[i])){u[f(i)]=f(p[i]);j=true;}return j;};for(int m:r)add(G.mv[m]);for(auto&q:z)add(q.p);for(auto&q:all)if(add(q.p))z.push_back(q);}
  // solving undoes turns, so the set must contain the inverse of each generator
  {set<Pm> have;for(auto&q:z)have.insert(q.p);size_t n=z.size();for(size_t i=0;i<n;i++){Pm v=pinv(z[i].p);if(have.count(v))continue;auto it=at.find(v);Z q;if(it!=at.end())q=all[it->second];else{q.l=z[i].l;q.n=z[i].n;q.p=v;for(int j=(int)z[i].w.size()-1;j>=0;j--)q.w.push_back(G.inv[z[i].w[j]]);}if(q.l!=z[i].l){fprintf(stderr,"inverse length\n");abort();}have.insert(v);z.push_back(q);}}
  for(auto&q:z){r.push_back(G.mv.size());G.mv.push_back(q.p);G.mf.push_back(100);WT.push_back(q.l);WORD.push_back(q.w);}
  return r;}
struct Stage{u64 F,F2;vector<Coord> c;vector<int> mvs;double valid=1;
  Stage(u64 F_,u64 F2_,bool g=true):F(F_),F2(F2_){assert((F&~F2)==0);
    for(int ty=0;ty<2;ty++){int lo=ty?20:0,hi=ty?50:20,o=ty?2:3;vector<int> nw;int rem=0;for(int i=lo;i<hi;i++)if(!(F>>i&1)){rem++;if(F2>>i&1)nw.push_back(i);}
      if(nw.empty())continue;bool all=(int)nw.size()==rem;if(all)nw.pop_back();int k=0;
      for(int i:nw){Coord q;q.type=ty;q.t=ty?60+2*(i-20):3*i;q.pos.fill(-1);for(int x=ty?60:0;x<(ty?120:60);x++)if(!(F>>pc(x)&1)){q.pos[x]=q.val.size();q.val.push_back(x);}q.n=q.val.size();q.start=q.pos[q.t];valid*=q.n-o*k++;c.push_back(q);}
      if(all&&!nw.empty())valid/=2;}
    if(g)mvs=gens(F,F2,valid);
  }
  static int sz(int ty){return ty?2:3;}
  void merge(int lim){vector<Coord> r;size_t i=0;while(i<c.size()){vector<Coord> g{c[i]};double v=c[i].n;size_t j=i+1;
      while(j<c.size()&&c[j].type==c[i].type){double w=v*(c[j].n-(int)(j-i)*sz(c[i].type));if(w>lim)break;v=w;g.push_back(c[j++]);}
      r.push_back(mergeC(g));i=j;}c=r;}
};
template<class T>T*big(u64 n){void*p=mmap(0,n*sizeof(T),PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);if(p==MAP_FAILED){perror("mmap");abort();}madvise(p,n*sizeof(T),MADV_HUGEPAGE);return(T*)p;}
template<class F>void par(u64 n,u64 chunk,F f){atomic<u64> nx{0};vector<thread> t;for(int i=0;i<NT;i++)t.emplace_back([&,i]{for(;;){u64 a=nx.fetch_add(chunk);if(a>=n)break;f(a,min(n,a+chunk),i);}});for(auto&x:t)x.join();}
// Depth table, 1 byte per raw index. 254 two pieces in one place, 255 never reached.
struct Table{Stage st;int k,kh;u64 N,NL,NH;vector<u64> mul;u8*d=0;vector<u64> hist;int maxd=0;
  Table(u64 F,u64 F2):st(F,F2){st.merge(250000);k=st.c.size();mul.assign(k,1);u64 lomax=min<u64>(300000,250000000/max<size_t>(1,st.mvs.size()));
    N=1;NL=1;kh=k;for(int i=k-1;i>=0;i--){mul[i]=N;N*=st.c[i].n;if(N<=lomax){NL=N;kh=i;}}NH=N/NL;}
  void marks(){d=big<u8>(N);
    auto coll=[&](u64 idx,int a,int b){for(int i=a;i<b;i++)for(int j=i+1;j<b;j++){auto&p=st.c[i];auto&q=st.c[j];if(p.type!=q.type)continue;int a1=idx/mul[i]%p.n,b1=idx/mul[j]%q.n;for(size_t u=0;u<p.sub.size();u++)for(size_t w=0;w<q.sub.size();w++)if(pc(p.sub[u].val[p.tup[a1][u]])==pc(q.sub[w].val[q.tup[b1][w]]))return true;}return false;};
    vector<char> loBad(NL,0);par(NL,1024,[&](u64 a,u64 b,int){for(u64 l=a;l<b;l++)loBad[l]=coll(l,kh,k);});
    // piece sets of the low coordinates as masks, to test against the high ones
    vector<u64> ms(NL,0);for(u64 l=0;l<NL;l++)for(int j=kh;j<k;j++){auto&q=st.c[j];int v=l/mul[j]%q.n;for(size_t w=0;w<q.sub.size();w++)ms[l]|=1ull<<pc(q.sub[w].val[q.tup[v][w]]);}
    par(NH,1,[&](u64 a,u64 b,int){for(u64 h=a;h<b;h++){u8*r=d+h*NL;if(coll(h*NL,0,kh)){memset(r,254,NL);continue;}u64 hm=0;for(int j=0;j<kh;j++){auto&q=st.c[j];int v=h*NL/mul[j]%q.n;for(size_t w=0;w<q.sub.size();w++)hm|=1ull<<pc(q.sub[w].val[q.tup[v][w]]);}for(u64 l=0;l<NL;l++)r[l]=(loBad[l]||(ms[l]&hm))?254:255;}});}
  void build(bool verbose=true){
    marks();int M=st.mvs.size();vector<int> loD(NL*M);vector<vector<int>> act(M*k);
    par(M,1,[&](u64 a,u64 b,int){for(u64 m=a;m<b;m++)for(int j=0;j<k;j++){act[m*k+j].resize(st.c[j].n);st.c[j].act(G.mv[st.mvs[m]],act[m*k+j].data());vector<char> hit(st.c[j].n);for(int v:act[m*k+j]){if(v<0||v>=st.c[j].n||hit[v]){fprintf(stderr,"generator is not a permutation of the stage\n");abort();}hit[v]=1;}}});
    par(NL,1024,[&](u64 a,u64 b,int){for(u64 l=a;l<b;l++)for(int m=0;m<M;m++){long s=0;for(int j=kh;j<k;j++){int v=l/mul[j]%st.c[j].n;s+=((long)act[m*k+j][v]-v)*(long)mul[j];}loD[l*M+m]=s;}});
    vector<u64> ls(NL+1);vector<pair<u16,int>> ll;for(u64 l=0;l<NL;l++){ls[l]=ll.size();for(int m=0;m<M;m++)if(loD[l*M+m])ll.push_back({(u16)m,loD[l*M+m]});}ls[NL]=ll.size();
    u64 s0=0;for(int j=0;j<k;j++)s0+=mul[j]*st.c[j].start;assert(d[s0]==255);d[s0]=0;
    vector<u8> wt;int wmax=1;for(int m:st.mvs){wt.push_back(WT[m]);wmax=max(wmax,(int)WT[m]);}
    auto lower=[&](u8*z,u8 v){u8 o=__atomic_load_n(z,__ATOMIC_RELAXED);while(o>v&&o!=254)if(__atomic_compare_exchange_n(z,&o,v,true,__ATOMIC_RELAXED,__ATOMIC_RELAXED))break;};
    hist.clear();int idle=0;for(int dep=0;idle<wmax;dep++){atomic<u64> cnt{0};
      par(NH,1,[&](u64 a,u64 b,int){u64 c=0;vector<pair<int,long>> hm;vector<long> hd(M);
        for(u64 h=a;h<b;h++){u8*r=d+h*NL;if(!memchr(r,dep,NL))continue;
          hm.clear();for(int m=0;m<M;m++){long s=0;for(int j=0;j<kh;j++){int v=h*NL/mul[j]%st.c[j].n;s+=((long)act[m*k+j][v]-v)*(long)mul[j];}hd[m]=s;if(s)hm.push_back({m,s});}
          for(u8*q=r;(q=(u8*)memchr(q,dep,r+NL-q));q++){u64 l=q-r;const int*L=&loD[l*M];c++;
            for(auto&x:hm)lower(q+x.second+L[x.first],dep+wt[x.first]);
            for(u64 e=ls[l];e<ls[l+1];e++)if(!hd[ll[e].first])lower(q+ll[e].second,dep+wt[ll[e].first]);}}
        cnt+=c;});
      hist.push_back(cnt);idle=cnt?0:idle+1;}
    while(hist.back()==0)hist.pop_back();maxd=hist.size()-1;u64 s=0;for(u64 x:hist)s+=x;
    if(verbose||s!=(u64)(st.valid+.5))printf("states %llu of %.0f raw %llu gens %d\n",(unsigned long long)s,st.valid,(unsigned long long)N,M);
    if(s!=(u64)(st.valid+.5)){printf("NOT ALL REACHED\n");exit(3);}}
};
