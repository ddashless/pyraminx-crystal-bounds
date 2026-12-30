// vjoin F M E Vin Vout budget maxtry [frac]   (F, M, E: masks of frozen pieces, F < M < E)
// V_M(y): turns that are enough for every position that fixes M and whose stage state (M to E) is y.
// V_F(x) = least T found such that for every y some solution w of x has |w| + V_M(state after w) <= T.
// Vin "-": M to E is the last stage (E = everything), V = depth. Method of tuttminx/vjoin.cpp, with new bitmap code.
#include "stage.h"
#include <immintrin.h>
struct P2{__m512i a[2];};
static inline P2 toP(const Pm&p){P2 r;for(int t=0;t<2;t++){alignas(64)u8 b[64];for(int i=0;i<64;i++)b[i]=i<60?p[t*60+i]-t*60:i;r.a[t]=_mm512_load_si512(b);}return r;}
static inline Pm fromP(const P2&p){Pm r;for(int t=0;t<2;t++){alignas(64)u8 b[64];_mm512_store_si512(b,p.a[t]);for(int i=0;i<60;i++)r[t*60+i]=b[i]+t*60;}return r;}
static inline P2 mulP(const P2&a,const P2&b){P2 r;for(int t=0;t<2;t++)r.a[t]=_mm512_permutexvar_epi8(b.a[t],a.a[t]);return r;}
static inline Pm invP(const Pm&p){Pm r;for(int i=0;i<120;i++)r[p[i]]=i;return r;}
struct Rng{u64 s;u64 operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s*0x2545F4914F6CDD1Dull;}};
static u64 mix(u64 z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;return z^(z>>31);}
// a list of rows: place of every row piece (bytes) and a 64-bit word
struct List{int K=0;u64 n=0;vector<vector<u8>> loc;vector<u64> w;
  void room(int k,u64 m){K=k;loc.resize(k);for(auto&v:loc)if(v.size()<m+64)v.resize(m+64);if(w.size()<m+64)w.resize(m+64);}};
// State of B = row (places of the row pieces, counted among the places still free, so there are no empty rows) x bit (places of the bit pieces)
struct Bits{vector<Coord> p;int K;Coord last;vector<int> radix,sz,ty;vector<u64> mul;u64 R=1;int maxd;vector<u64*> bm;vector<List> ls;vector<char> stored;vector<u64> hist;
  static const int B=64;
  void decode(u64 r,u8*out)const{ // row number -> places
    u32 used[2]={0,0};for(int z=0;z<K;z++){int v=r/mul[z]%radix[z];int s=sz[z],c=v/s,f=v%s;u32&U=used[ty[z]];int q=0;for(;;q++)if(!(U>>q&1)){if(c==0)break;c--;}U|=1u<<q;out[z]=q*s+f;}}
  Bits(Table&T,const vector<u64>&hi,int mx,int tmin){Stage st(T.st.F,T.st.F2,false);maxd=mx;hist=hi;
    vector<int> bg;int bn=0;for(int t=0;t<2;t++){vector<int> g;int n=1;for(int i=(int)st.c.size()-1;i>=0;i--)if(st.c[i].type==t){int f=st.c[i].n-(int)g.size()*Stage::sz(t);if(n*f>64)break;n*=f;g.push_back(i);}if(!g.empty()&&n>bn){bn=n;bg=g;}}
    vector<Coord> g;for(int i:bg)g.push_back(st.c[i]);last=mergeC(g);
    for(int i=0;i<(int)st.c.size();i++)if(find(bg.begin(),bg.end(),i)==bg.end())p.push_back(st.c[i]);
    K=p.size();int cnt[2]={0,0};for(auto&q:p){ty.push_back(q.type);sz.push_back(Stage::sz(q.type));radix.push_back(q.n-sz.back()*cnt[q.type]++);}
    mul.assign(K,1);for(int z=K-1;z>=0;z--){mul[z]=R;R*=radix[z];}assert(R<(1ull<<32));
    bm.assign(maxd+1,nullptr);tmin=max(tmin,0);for(int t=tmin;t<maxd;t++)bm[t]=big<u64>(R);
    par(R,4096,[&](u64 a,u64 b,int){int loc[121];u8 o[20];for(u64 r=a;r<b;r++){decode(r,o);for(int z=0;z<K;z++)loc[p[z].t]=o[z];
        for(int v=0;v<last.n;v++){for(size_t s=0;s<last.sub.size();s++)loc[last.sub[s].t]=last.tup[v][s];
          u64 id=0;bool bad=false;for(int j=0;j<T.k;j++){auto&q=T.st.c[j];long k=0;for(auto&s:q.sub)k=k*s.n+loc[s.t];int x=q.rk[k];if(x<0){bad=true;break;}id+=T.mul[j]*x;}
          if(bad)continue;int d=T.d[id];if(d>=254)continue;for(int t=tmin;t<d;t++)bm[t][r]|=1ull<<v;}}});
    ls.resize(maxd+1);stored.assign(maxd+1,0);double mem=0;
    for(int t=maxd-1;t>=tmin;t--){atomic<u64> c{0},e{0};par(R,65536,[&](u64 a,u64 b,int){u64 x=0,y=0;for(u64 r=a;r<b;r++)if(bm[t][r]){x++;y+=__builtin_popcountll(bm[t][r]);}c+=x;e+=y;});u64 w=0;for(int d=t+1;d<=maxd;d++)w+=hist[d];if(e!=w){printf("bitmap mismatch t %d %llu %llu\n",t,(unsigned long long)e,(unsigned long long)w);abort();}
      if(mem+c*(K+8.)<1.5e9){mem+=c*(K+8.);stored[t]=1;auto&L=ls[t];L.room(K,c);u64 n=0;for(u64 r=0;r<R;r++)if(bm[t][r]){u8 o[20];decode(r,o);for(int z=0;z<K;z++)L.loc[z][n]=o[z];L.w[n++]=bm[t][r];}L.n=n;}}
  }
  // keep only states whose image under u is still above t. src may be the output list itself.
  struct Tab{__m512i pa[20];__m512i X;};
  Tab tab(const Pm&u)const{Tab r;int a[64];for(int z=0;z<K;z++){alignas(64)u8 b[64];memset(b,0,64);p[z].act(u,a);for(int v=0;v<p[z].n;v++)b[v]=a[v];r.pa[z]=_mm512_load_si512(b);}
    alignas(64)u8 ix[64];last.act(u,a);for(int v=0;v<64;v++)ix[v]=v<last.n?a[v]:63;r.X=_mm512_load_si512(ix);return r;}
  inline void index(const Tab&T,const __m512i*loc,u32*out)const{ // 64 rows at once
    __m512i cu[20],nl[20];__m512i acc[4];for(auto&x:acc)x=_mm512_setzero_si512();static const __m512i three=_mm512_set1_epi8(3);
    for(int z=0;z<K;z++){__m512i l=_mm512_permutexvar_epi8(loc[z],T.pa[z]);__m512i below=_mm512_setzero_si512();const __m512i s=_mm512_set1_epi8(sz[z]);
      // compare places directly: a different cubie of the same type has all its places above or below
      for(int y=0;y<z;y++)if(ty[y]==ty[z])below=_mm512_mask_add_epi8(below,_mm512_cmplt_epu8_mask(nl[y],l),below,s);
      nl[z]=l;__m512i v=_mm512_sub_epi8(l,below);__m512i rx=_mm512_set1_epi32((int)mul[z]);
      acc[0]=_mm512_add_epi32(acc[0],_mm512_mullo_epi32(_mm512_cvtepu8_epi32(_mm512_castsi512_si128(v)),rx));
      acc[1]=_mm512_add_epi32(acc[1],_mm512_mullo_epi32(_mm512_cvtepu8_epi32(_mm512_extracti32x4_epi32(v,1)),rx));
      acc[2]=_mm512_add_epi32(acc[2],_mm512_mullo_epi32(_mm512_cvtepu8_epi32(_mm512_extracti32x4_epi32(v,2)),rx));
      acc[3]=_mm512_add_epi32(acc[3],_mm512_mullo_epi32(_mm512_cvtepu8_epi32(_mm512_extracti32x4_epi32(v,3)),rx));}
    for(int i=0;i<4;i++)_mm512_storeu_si512(out+16*i,acc[i]);}
  void filter(const Pm&u,int t,List&o,bool fresh,int t0)const{
    const u64*b=bm[t];Tab T=tab(u);auto perm=[&](u64 w){return (u64)_mm512_bitshuffle_epi64_mask(_mm512_set1_epi64(w),T.X);};
    bool full=fresh&&!stored[t0];const List&S=fresh&&!full?ls[t0]:o;u64 n=full?R:S.n,m=0;
    if(!fresh||!full){if(fresh)o.room(K,S.n);}
    alignas(64) u32 ix[2][64];const u64 pre=64;
    // block pipeline: compute indices one block ahead and prefetch
    alignas(64) u8 fl[2][20][64];u64 fw[2][64];int fn[2]={0,0};
    auto load=[&](u64 a,int s)->bool{if(a>=n){fn[s]=0;return false;}int c=min<u64>(64,n-a);fn[s]=c;__m512i L[20];
      if(full){int q=0;for(int i=0;i<c;i++){u64 w=bm[t0][a+i];if(!w)continue;u8 d[20];decode(a+i,d);for(int z=0;z<K;z++)fl[s][z][q]=d[z];fw[s][q++]=w;}fn[s]=q;}
      else{for(int z=0;z<K;z++)memcpy(fl[s][z],&S.loc[z][a],64);memcpy(fw[s],&S.w[a],64*8);}
      for(int z=0;z<K;z++)L[z]=_mm512_load_si512(fl[s][z]);index(T,L,ix[s]);for(int i=0;i<fn[s];i++)_mm_prefetch((const char*)&b[ix[s][i]],_MM_HINT_T0);return true;};
    (void)pre;u64 a=0;int s=0;bool have=load(0,0);while(have){a+=64;bool nx=load(a,s^1);
      u64 keep=0;alignas(64)u64 nw[64];for(int i=0;i<fn[s];i++){nw[i]=fw[s][i]&perm(b[ix[s][i]]);keep|=(u64)(nw[i]!=0)<<i;}
      if(keep){int c=__builtin_popcountll(keep);if(full)o.room(K,o.w.size()<m+192?2*m+4096:0);
        for(int z=0;z<K;z++)_mm512_storeu_si512(&o.loc[z][m],_mm512_maskz_compress_epi8(keep,_mm512_load_si512(fl[s][z])));
        u64 k2=keep,q=m;while(k2){int i=__builtin_ctzll(k2);k2&=k2-1;o.w[q++]=nw[i];}m+=c;}
      s^=1;have=nx;}
    o.n=m;}
};
struct Acts{int k,M;vector<vector<int>> d;vector<P2> mp;vector<int> w;
  Acts(Table&A){k=A.k;M=A.st.mvs.size();d.resize(M*k);for(int m=0;m<M;m++){mp.push_back(toP(G.mv[A.st.mvs[m]]));w.push_back(WT[A.st.mvs[m]]);for(int j=0;j<k;j++){auto&q=A.st.c[j];d[m*k+j].resize(q.n);q.act(G.mv[A.st.mvs[m]],d[m*k+j].data());}}}};
static void saveV(const string&f,const u8*d,u64 N,int base){string t=f+".tmp";FILE*o=fopen(t.c_str(),"wb");if(!o){perror("open");exit(1);}u64 h[2]={N,(u64)base};fwrite(h,8,2,o);for(u64 i=0;i<N;){u64 n=min<u64>(N-i,1<<28);if(fwrite(d+i,1,n,o)!=n){perror("write");exit(1);}i+=n;}fclose(o);rename(t.c_str(),f.c_str());}
static int loadV(const string&f,Table&B){FILE*o=fopen(f.c_str(),"rb");u64 h[2];if(!o||fread(h,8,2,o)!=2||h[0]!=B.N){printf("bad V file %s\n",f.c_str());exit(1);}B.d=big<u8>(B.N);for(u64 i=0;i<B.N;){u64 n=fread(B.d+i,1,min<u64>(B.N-i,1<<28),o);if(!n){printf("short\n");exit(1);}i+=n;}fclose(o);return h[1];}
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  u64 F0=strtoul(v[1],0,16),Mi=strtoul(v[2],0,16),E=strtoul(v[3],0,16);int maxtry=atoi(v[7]);double budget=atof(v[6]),frac=c>8?atof(v[8]):1;const int SL=getenv("SL")?atoi(getenv("SL")):4;
  Table B(Mi,E);int base=0;
  if(!strcmp(v[4],"-")){if(E!=ALL){printf("last stage must end solved\n");exit(1);}string cf=string("V/depth_")+v[2];if(!access(cf.c_str(),R_OK))loadV(cf,B);else{const char*oc=getenv("CAP");string so=oc?oc:"";if(getenv("CAPL")){setenv("CAP",getenv("CAPL"),1);Table B2(Mi,E);B2.build();if(oc)setenv("CAP",so.c_str(),1);else unsetenv("CAP");B.d=B2.d;}else B.build();saveV(cf,B.d,B.N,0);}}
  else base=loadV(v[4],B);
  vector<u64> hv(256);{mutex mu;par(B.N,1<<22,[&](u64 a,u64 b,int){vector<u64> h(256);for(u64 i=a;i<b;i++)h[B.d[i]]++;lock_guard<mutex> g(mu);for(int i=0;i<256;i++)hv[i]+=h[i];});}
  int mx=0;for(int i=0;i<250;i++)if(hv[i])mx=i;u64 nb=0;for(int i=0;i<=mx;i++)nb+=hv[i];if(nb!=(u64)(B.st.valid+.5)){printf("B states missing\n");exit(1);}
  printf("B %llu states V %d..%d\n",(unsigned long long)nb,base,base+mx);
  Table A(F0,Mi);A.build();printf("A max %d gens %zu time %.0f\n",A.maxd,A.st.mvs.size(),el());
  int KF=getenv("KF")?atoi(getenv("KF")):60;int F=max(0,A.maxd+mx-KF);
  vector<double> tail(mx+2,0);for(int t=mx-1;t>=0;t--)tail[t]=tail[t+1]+hv[t+1];
  double memw=1.1*nb/18*8;int tlow=max(0,mx-(int)((getenv("MEM")?atof(getenv("MEM")):6e9)/memw));vector<int> qa(A.maxd+1);int tmin=mx-1;
  auto cst=[&](int a,int t){if(t>=mx)return 0.;double w=min(tail[t],nb/18.0);return A.hist[a]*((getenv("WC")?atof(getenv("WC")):1.5e-4)+w*2*6e-9)/4;};
  auto tot=[&](int T,int tc){double s=0;for(int a=0;a<=A.maxd;a++)if(a+mx>F)s+=cst(a,max(F-a,min(T-a,tc)));return s;};
  int T=A.maxd+mx;while(T>F&&T-1-A.maxd>=tlow&&tot(T-1,mx)<0.4*budget)T--;int tc=mx;while(tc>tlow&&tot(T,tc-1)<budget)tc--;
  if(getenv("CAPT")){T=max(F+1,atoi(getenv("CAPT"))-base);tc=mx;} // largest value aimed at, set by hand
  printf("cap %d common %d expected %.0f s\n",T+base,tc+base,tot(T,tc));
  for(int a=0;a<=A.maxd;a++){qa[a]=max(F-a,min(T-a,tc));if(a+mx>F)tmin=min(tmin,qa[a]);}
  tmin=max(tlow,tmin-SL);printf("start thresholds:");for(int a=0;a<=A.maxd;a++)if(a+mx>F)printf(" %d:%d",a,qa[a]);puts("");
  Bits b(B,hv,mx,tmin);munmap(B.d,B.N);printf("rows %llu x %d, bitmaps done %.0f\n",(unsigned long long)b.R,b.last.n,el());
  Acts ac(A);int k=A.k,M=ac.M;u8*V=big<u8>(A.N);memset(V,255,A.N);
  // checkpoint: finished values only, reused on restart (each is final once written)
  string ck=string(v[5])+".ckpt";if(frac>=1&&!access(ck.c_str(),R_OK)){Table C0(F0,Mi);int b0=loadV(ck,C0);if(b0!=base+F){printf("checkpoint does not fit\n");exit(1);}memcpy(V,C0.d,A.N);u64 z=0;for(u64 i=0;i<A.N;i++)z+=V[i]<250;munmap(C0.d,C0.N);printf("checkpoint: %llu values\n",(unsigned long long)z);}
  atomic<bool> fin{false};thread ckt([&]{int s=0;while(!fin){this_thread::sleep_for(chrono::seconds(1));if(++s%600==0&&frac>=1&&!fin)saveV(ck,V,A.N,base+F);}});
  u64 thr=frac>=1?~0ull:(u64)(frac*18446744073709551615.0);atomic<u64> cx{0},walks{0},inhc{0};vector<double> lt(A.maxd+2);double tb0=el();
  for(int lev=0;lev<=A.maxd;lev++){lt[lev]=el();printf("level %d at %.0f, searched %llu\n",lev,lt[lev],(unsigned long long)cx);
  par(A.N,max<u64>(1,min<u64>(8192,A.N/256)),[&](u64 ha,u64 hb,int){Rng rg{mix(ha*7919+1)|1};List li;vector<int> val(k),cur(k);vector<u16> ord(M);iota(ord.begin(),ord.end(),0);vector<Pm> us;vector<int> Ls;vector<u64> seen;
    for(u64 x=ha;x<hb;x++){int a=lev;if(A.d[x]!=lev||V[x]!=255)continue;if(a+mx<=F){V[x]=F;continue;}
      for(int j=0;j<k;j++)val[j]=x/A.mul[j]%A.st.c[j].n;
      if(frac<1&&mix(x)>thr){V[x]=min(250,a+mx);continue;}
      int inh=a+mx;for(int m=0;m<M;m++){long dl=0;for(int j=0;j<k;j++)dl+=((long)ac.d[m*k+j][val[j]]-val[j])*(long)A.mul[j];if(A.d[x+dl]<a)inh=min(inh,V[x+dl]+ac.w[m]);}
      if(inh<=max(F,a+qa[a])){V[x]=inh;inhc++;continue;}cx++;
      auto walk=[&](int L,P2&w)->bool{copy(val.begin(),val.end(),cur.begin());u64 id=x;bool first=true;int lastm=-1;
        for(int r=L;r>0;){if(A.d[id]==0&&r<L&&r<4)return false;bool ok=false;
          for(int i=0;i<M;i++){int s=i+rg()%(M-i);swap(ord[i],ord[s]);int m=ord[i];if(lastm>=0&&G.mf[A.st.mvs[m]]<12&&G.mf[A.st.mvs[m]]==G.mf[A.st.mvs[lastm]])continue;int wt=ac.w[m];if(wt>r)continue;long dl=0;for(int j=0;j<k;j++)dl+=((long)ac.d[m*k+j][cur[j]]-cur[j])*(long)A.mul[j];
            int nd=A.d[id+dl];
            if(nd<=r-wt){r-=wt;id+=dl;for(int j=0;j<k;j++)cur[j]=ac.d[m*k+j][cur[j]];w=first?ac.mp[m]:mulP(ac.mp[m],w);first=false;lastm=m;ok=true;break;}}
          if(!ok)return false;}
        return A.d[id]==0;};
      Pm e1;iota(e1.begin(),e1.end(),0);P2 w=toP(e1);if(a){int g=0;while(!walk(a,w)&&g<10000)g++;if(g>=10000){printf("walk failed\n");exit(1);}}
      P2 W1i=toP(invP(fromP(w)));int t=qa[a];
      us.clear();Ls.clear();seen.clear();auto key=[&](const P2&w){Pm p=fromP(w);u64 z=0;for(int i=0;i<120;i+=8){u64 q;memcpy(&q,&p[i],8);z=mix(z^q);}return z;};
      seen.push_back(key(w));const int tend=min(mx,inh-a);bool fresh=true,empty=t>=tend;int tr=0,sl=0,dup=0;if(t>=2&&t-2>=tmin&&tail[t-2]<0.05*nb)sl=2;
      auto apply=[&](const Pm&u,int e){int th=t-e;if(th>=mx){empty=true;return;}if(th<tmin)return;b.filter(u,th,li,fresh,t);fresh=false;if(!li.n)empty=true;};
      while(!empty){
        if(tr>=maxtry){t++;tr=0;if(t>=tend){t=tend;break;}if(fresh)continue;for(size_t i=0;i<us.size()&&!empty;i++)apply(us[i],Ls[i]);
          if(!empty)apply(e1,0);continue;}
        int e=sl?rg()%(sl+1):0;tr++;if(a+e==0){if(sl<SL)sl++;continue;}P2 z;bool ok=walk(a+e,z);if(ok){u64 q=key(z);if(find(seen.begin(),seen.end(),q)!=seen.end())ok=false;else seen.push_back(q);}
        if(!ok){if(++dup>3&&sl<SL){sl++;dup=0;}continue;}
        if(tr%10==9&&sl<SL)sl++;
        us.push_back(fromP(mulP(z,W1i)));Ls.push_back(e);apply(us.back(),e);}
      walks+=us.size();V[x]=max(a+t,F);}
  });}
  fin=true;ckt.join();printf("inherited %llu searched %llu; seconds per depth",(unsigned long long)inhc,(unsigned long long)cx);lt[A.maxd+1]=el();for(int a=0;a<=A.maxd;a++)if(lt[a+1]-lt[a]>=1)printf(" %d:%.0f",a,lt[a+1]-lt[a]);puts("");
  vector<u64> h(256);for(u64 i=0;i<A.N;i++)h[V[i]]++;int lo=-1,hi=0;u64 n=0;double m=0;for(int i=0;i<250;i++)if(h[i]){if(lo<0)lo=i;hi=i;n+=h[i];m+=(double)i*h[i];}
  printf("search time %.0f\n",el()-tb0);printf("VJOIN %s %s %s states %llu walks %.1f V %d..%d mean %.2f time %.0f\n",v[1],v[2],v[3],(unsigned long long)n,(double)walks/cx,base+lo,base+hi,base+m/n,el());printf("VHIST %s %s",v[1],v[2]);for(int i=lo;i<=hi;i++)if(h[i])printf(" %d:%llu",base+i,(unsigned long long)h[i]);puts("");
  if(n!=(u64)(A.st.valid+.5)){printf("STATES MISSING\n");exit(1);}
  if(frac>=1){for(u64 i=0;i<A.N;i++)if(V[i]<250)V[i]-=F;saveV(v[5],V,A.N,base+F);unlink(ck.c_str());}
}
