// relax F M Vin Vout seconds [maxgens] : lowers values from the top down. V(x) = min(V(x), |g| + V(x after g)) for every macro g in mac/ (and its inverse).
// Each change keeps V a proved upper bound: do g, then what is enough for the state reached. Works on depth tables too.
#include "stage.h"
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  u64 F=strtoul(v[1],0,16),M=strtoul(v[2],0,16);double lim=atof(v[5]);size_t mg=c>6?atof(v[6]):1e9;setenv("CAP","1",1);unsetenv("WORK");char fn[99];sprintf(fn,"mac/%013lx.txt",F);
  vector<pair<int,Pm>> g;Pm id;iota(id.begin(),id.end(),0);for(int m=0;m<48;m++){bool ok=true;for(int i=0;i<120;i++)if((F>>pc(i)&1)&&G.mv[m][i]!=i)ok=false;if(ok)g.push_back({cw(m),G.mv[m]});}
  {map<Pm,int> all;ifstream f(fn);string l;while(getline(f,l)){istringstream is(l);Pm p=id;int x,n=0;while(is>>x){p=Geo::mul(G.mv[x],p);n+=cw(x);}Pm q;for(int i=0;i<120;i++){q[p[i]]=i;if(p[i]!=i&&(F>>pc(i)&1)){printf("bad macro\n");return 1;}}for(auto&z:{p,q}){auto it=all.find(z);if(it==all.end()||it->second>n)all[z]=n;}}for(auto&x:all)g.push_back({x.second,x.first});}
  Table A(F,M);stable_sort(g.begin(),g.end(),[](auto&a,auto&b){return a.first<b.first;});if(g.size()>mg)g.resize(mg);
  // drop macros that act on the stage like an earlier one
  {set<vector<u8>> s;vector<pair<int,Pm>> h;for(auto&x:g){vector<u8> k;bool idt=true;for(auto&q:A.st.c)for(auto&z:q.sub)for(int y:z.val){k.push_back(x.second[y]);idt&=x.second[y]==y;}if(!idt&&s.insert(k).second)h.push_back(x);}g=h;}
  FILE*f=fopen(v[3],"rb");u64 h[2];if(!f||fread(h,8,2,f)!=2||h[0]!=A.N){printf("bad file\n");return 1;}u8*V=big<u8>(A.N);for(u64 i=0;i<A.N;){u64 n=fread(V+i,1,min<u64>(A.N-i,1<<28),f);if(!n)return 1;i+=n;}fclose(f);
  vector<int> t;vector<vector<int>> loc;struct S{int j,n;const Coord*q;};int k=A.k;vector<vector<vector<u8>>> tb(g.size()); // tb[g][piece][value] -> value
  vector<const Coord*> ps;vector<int> cj;for(int j=0;j<k;j++)for(auto&z:A.st.c[j].sub){ps.push_back(&z);cj.push_back(j);}int P=ps.size();
  vector<u8> T(g.size()*2*64);for(size_t i=0;i<g.size();i++)for(int y=0;y<P;y++)for(int q=0;q<ps[y]->n;q++)T[i*128+64*ps[y]->type+q]=ps[y]->pos[g[i].second[ps[y]->val[q]]]; // pieces of one kind share the value list
  vector<atomic<u64>> hs(256);for(auto&x:hs)x=0;par(A.N,1<<20,[&](u64 a,u64 b,int){u64 q[256]={};for(u64 i=a;i<b;i++)q[V[i]]++;for(int i=0;i<256;i++)hs[i]+=q[i];});int mx=0,mn=255;for(int i=249;i>=0;i--)if(hs[i]){mx=max(mx,i);mn=i;}
  printf("macros %zu, base %llu, top %d:",g.size(),(unsigned long long)h[1],mx);for(int i=mx;i>mx-8&&i>=0;i--)printf(" %llu",(unsigned long long)hs[i]);printf(" time %.0f\n",el());
  for(int lv=mx;lv>mn&&el()<lim;lv--){vector<vector<u32>> r(NT);par(A.N,1<<20,[&](u64 a,u64 b,int id){for(u64 i=a;i<b;i++)if(V[i]==lv)r[id].push_back(i);});vector<u32> R;for(auto&x:r)R.insert(R.end(),x.begin(),x.end());
    atomic<u64> fail{0},skip{0},tr{0};par(R.size(),256,[&](u64 a,u64 b,int){if(el()>lim){skip+=b-a;return;}u64 n=0;for(u64 e=a;e<b;e++){u64 x=R[e];int l[24];for(int y=0,j=0;j<k;j++){auto&u=A.st.c[j].tup[x/A.mul[j]%A.st.c[j].n];for(size_t z=0;z<A.st.c[j].sub.size();z++)l[y++]=u[z];}
        int best=lv;size_t lastg=g.size();for(size_t i=0;i<lastg;i++){int w=g[i].first;if(w+mn>=best)break;n++;const u8*t=&T[i*128];u64 s=0;int y=0;for(int j=0;j<k;j++){auto&q=A.st.c[j];int o=0;for(auto&z:q.sub){o=o*z.n+t[64*z.type+l[y]];y++;}s+=A.mul[j]*q.rk[o];}
          int nv=V[s]+w;if(nv<best){best=nv;if(lastg==g.size())lastg=min(g.size(),i+200);}} // a first success, then a short look for better
        if(best<lv)V[x]=best;else fail++;}tr+=n;});
    printf("level %d states %zu stay %llu skipped %llu tries %.3g time %.0f\n",lv,R.size(),(unsigned long long)fail,(unsigned long long)skip,(double)tr,el());}
  vector<u64> hh(256);for(u64 i=0;i<A.N;i++)hh[V[i]]++;printf("RELAXED %s %s :",v[1],v[2]);for(int i=0;i<250;i++)if(hh[i])printf(" %llu:%llu",(unsigned long long)(i+h[1]),(unsigned long long)hh[i]);puts("");
  string o=string(v[4])+".tmp";f=fopen(o.c_str(),"wb");fwrite(h,8,2,f);for(u64 i=0;i<A.N;){u64 n=fwrite(V+i,1,min<u64>(A.N-i,1<<28),f);if(!n)return 1;i+=n;}fclose(f);rename(o.c_str(),v[4]);}
