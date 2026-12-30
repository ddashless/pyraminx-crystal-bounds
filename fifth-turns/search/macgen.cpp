// macgen MASK L : words of length 2..L of the whole puzzle that fix every piece in MASK, not splitting into shorter such words.
#include "geo.h"
static Geo G;
static int cw(int m){return m%4==0||m%4==3?1:2;} // fifth turns
template<class V>static int cost(const V&w){int s=0;for(int m:w)s+=cw(m);return s;}
struct R{u64 k;u32 w;}; // word base 49, up to 5 letters
int main(int c,char**v){u64 F=strtoull(v[1],0,16);int L=atoi(v[2]);int hl=(L+1)/2;vector<int> fr;for(int i=0;i<120;i++)if((F>>pc(i)&1)&&(i<60?i%3==0:i%2==0))fr.push_back(i);
  vector<u64> Z(120*120);mt19937_64 rg(5);for(auto&z:Z)z=rg();auto key=[&](const Pm&p){u64 h=0;for(int x:fr)h^=Z[x*120+p[x]];return h;};auto fkey=[&](const Pm&p){u64 h=0;for(int x=0;x<120;x++)h^=Z[x*120+p[x]];return h;};
  int nbv[12][12];for(int a=0;a<12;a++)for(int b=0;b<12;b++){bool com=true;for(int i=0;i<120;i++)if(Geo::mul(G.mv[a*4],G.mv[b*4])[i]!=Geo::mul(G.mv[b*4],G.mv[a*4])[i]){com=false;break;}nbv[a][b]=com;}
  vector<R> r;Pm id;iota(id.begin(),id.end(),0);
  function<void(const Pm&,int,int,u32)> rec=[&](const Pm&p,int d,int last,u32 w){r.push_back({key(p),w});if(d==hl)return;for(int m=0;m<48;m++){int f=G.mf[m];if(last>=0&&nbv[f][last]&&f<=last)continue;rec(Geo::mul(G.mv[m],p),d+1,f,w*49+m+1);}};rec(id,0,-1,0);
  sort(r.begin(),r.end(),[](const R&a,const R&b){return a.k!=b.k?a.k<b.k:a.w<b.w;});
  auto dec=[&](u32 w){vector<int> o;while(w){o.push_back(w%49-1);w/=49;}reverse(o.begin(),o.end());return o;};
  bool dead[12]={};for(int f=0;f<12;f++)for(int x:fr)if(G.mv[f*4][x]!=x)dead[f]=true;
  mutex mu;map<Pm,vector<u8>> res;atomic<size_t> nx{0};vector<size_t> st;for(size_t i=0;i<r.size();){size_t j=i;while(j<r.size()&&r[j].k==r[i].k)j++;if(j-i>1&&j-i<4000)st.push_back(i);if(j-i>=4000)fprintf(stderr,"big group %zu\n",j-i);i=j;}
  vector<thread> th;for(int t=0;t<4;t++)th.emplace_back([&]{map<Pm,vector<u8>> lo;for(;;){size_t q=nx++;if(q>=st.size())break;size_t i0=st[q],j0=i0;while(j0<r.size()&&r[j0].k==r[i0].k)j0++;
      vector<vector<int>> ws;for(size_t i=i0;i<j0;i++)ws.push_back(dec(r[i].w));
      for(auto&a:ws)for(auto&b:ws){int l=a.size()+b.size();if(l<2||l>L||a.size()<b.size()||a.size()>b.size()+1)continue;if(&a==&b)continue;
        vector<u8> w(a.begin(),a.end());for(int k=(int)b.size()-1;k>=0;k--)w.push_back(G.inv[b[k]]);
        if(G.mf[w[a.size()-1]]==G.mf[w[a.size()%l]]&&b.size())continue; // cancels
        Pm p=id;bool ok=true;for(int k=0;k<l;k++){p=Geo::mul(G.mv[w[k]],p);if(k<l-1){bool fx=true;for(int x:fr)if(p[x]!=x){fx=false;break;}if(fx){ok=false;break;}}}
        if(!ok)continue;for(int x:fr)if(p[x]!=x)ok=false;if(!ok||p==id)continue;auto it=lo.find(p);if(it==lo.end()||cost(it->second)>cost(w)||(cost(it->second)==cost(w)&&w<it->second))lo[p]=w;}}
    lock_guard<mutex> g(mu);for(auto&x:lo){auto it=res.find(x.first);if(it==res.end()||cost(it->second)>cost(x.second)||(cost(it->second)==cost(x.second)&&x.second<it->second))res[x.first]=x.second;}});
  for(auto&t:th)t.join();
  char fn[99];sprintf(fn,"mac/%013lx.txt",F);FILE*f=fopen(fn,"w");map<tuple<int,int,int>,int> h;for(auto&x:res){int nc=0,ne=0;for(int i=0;i<120;i++)if(x.first[i]!=i&&(i<60?1:1))(i<60?nc:ne)++;int cc=0,ee=0;for(int i=0;i<60;i+=3)cc+=x.first[i]!=i;for(int i=60;i<120;i+=2)ee+=x.first[i]!=i;for(u8 m:x.second)fprintf(f,"%d ",m);fprintf(f,"\n");h[{(int)x.second.size(),cc,ee}]++;}fclose(f);
  printf("%013lx halves %zu macros %zu:",F,r.size(),res.size());int n=0;for(auto&x:h)if(n++<60)printf(" %d/%dc%de:%d",get<0>(x.first),get<1>(x.first),get<2>(x.first),x.second);puts("");}
