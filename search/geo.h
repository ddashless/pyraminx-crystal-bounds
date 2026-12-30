// Pyraminx Crystal model. Faces 0..11 (0 top, 1-5 upper ring, 6-10 lower ring, 11 bottom).
// Points: 0..59 corner stickers (3*corner+k), 60..119 edge stickers (60+2*edge+k). Pieces: 0..19 corners, 20..49 edges.
// One corner C0 is held still: a turn of one of its three faces is written as the opposite turn of everything else.
#pragma once
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
using namespace std;
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef array<u8,120> Pm;
static inline int pc(int x){return x<60?x/3:20+(x-60)/2;}
struct Geo{
  int nb[12][5]; int cf[20][3], ef[30][2]; int C0; vector<Pm> mv; vector<int> mf,mt,inv; bool lay[50][12];
  static Pm mul(const Pm&a,const Pm&b){Pm r;for(int i=0;i<120;i++)r[i]=a[b[i]];return r;} // a after b
  Geo(){
    auto U=[](int i){return 1+(i%5+5)%5;};auto L=[](int i){return 6+(i%5+5)%5;};
    for(int i=0;i<5;i++){nb[0][i]=U(i);nb[11][4-i]=L(i);int a[5]={0,U(i-1),L(i),L(i+1),U(i+1)};copy(a,a+5,nb[U(i)]);int b[5]={11,L(i+1),U(i),U(i-1),L(i-1)};copy(b,b+5,nb[L(i)]);}
    int nc=0,ne=0;for(int a=0;a<12;a++)for(int k=0;k<5;k++){int b=nb[a][k],c=nb[a][(k+1)%5];if(a<b&&a<c){cf[nc][0]=a;cf[nc][1]=b;cf[nc][2]=c;nc++;}if(a<b){ef[ne][0]=a;ef[ne][1]=b;ne++;}}assert(nc==20&&ne==30);
    auto adj=[&](int a,int b){return count(nb[a],nb[a]+5,b)>0;};
    auto cs=[&](int f,int g,int h){for(int c=0;c<20;c++)for(int k=0;k<3;k++)if(cf[c][k]==f){int s=0;for(int j=0;j<3;j++)s+=cf[c][j]==g||cf[c][j]==h;if(s==2)return 3*c+k;}abort();};
    auto es=[&](int f,int g){for(int e=0;e<30;e++)for(int k=0;k<2;k++)if(ef[e][k]==f&&ef[e][1-k]==g)return 60+2*e+k;abort();};
    for(int F=0;F<12;F++){for(int c=0;c<20;c++)lay[c][F]=count(cf[c],cf[c]+3,F);for(int e=0;e<30;e++)lay[20+e][F]=ef[e][0]==F||ef[e][1]==F||(adj(ef[e][0],F)&&adj(ef[e][1],F));}
    C0=-1;for(int c=0;c<20;c++)if(cf[c][0]==9&&cf[c][1]+cf[c][2]==21)C0=c;assert(C0>=0);
    for(int F=0;F<12;F++){int rho[12];iota(rho,rho+12,0);for(int k=0;k<5;k++)rho[nb[F][k]]=nb[F][(k+1)%5];
      int op=-1;for(int g=0;g<12;g++)if(g!=F&&!adj(F,g))
        if(none_of(nb[F],nb[F]+5,[&](int z){return adj(z,g);}))op=g; // opposite face: no common neighbour does not occur, handled below
      // rotation about F also turns the ring next to the opposite face
      for(int g=0;g<12;g++){if(g==F||adj(F,g))continue;int c=0;for(int k=0;k<5;k++)c+=adj(g,nb[F][k]);if(c==0)op=g;}
      if(op<0)for(int g=0;g<12;g++)if(g!=F&&!adj(F,g)){bool all=true;for(int k=0;k<5;k++)if(nb[F][k]!=g&&adj(g,nb[F][k]))all=false;if(all)op=g;}
      assert(op>=0);
      // image of a lower face = the one adjacent to the images of its two upper neighbours, not F
      for(int g=0;g<12;g++)if(g!=F&&g!=op&&!adj(F,g)){vector<int> n;for(int k=0;k<5;k++)if(adj(g,nb[F][k]))n.push_back(rho[nb[F][k]]);assert(n.size()==2);for(int h=0;h<12;h++)if(h!=F&&adj(h,n[0])&&adj(h,n[1]))rho[g]=h;}
      Pm full;for(int c=0;c<20;c++)for(int k=0;k<3;k++)full[3*c+k]=cs(rho[cf[c][k]],rho[cf[c][(k+1)%3]],rho[cf[c][(k+2)%3]]);
      for(int e=0;e<30;e++)for(int k=0;k<2;k++)full[60+2*e+k]=es(rho[ef[e][k]],rho[ef[e][1-k]]);
      bool comp=lay[C0][F];Pm id,p;iota(id.begin(),id.end(),0);Pm fi;for(int i=0;i<120;i++)fi[full[i]]=i;
      for(int i=0;i<120;i++){bool in=lay[pc(i)][F];p[i]=comp?(in?i:fi[i]):(in?full[i]:i);}
      Pm q=p;int base=mv.size();for(int e=1;e<5;e++){mv.push_back(q);mf.push_back(F);mt.push_back(e);inv.push_back(base+4-e);q=mul(p,q);}assert(q==id);
      for(int i=0;i<3;i++)assert(p[3*C0+i]==3*C0+i);}
    for(auto&m:mv)for(int i=0;i<120;i++)assert((pc(m[i])<20)==(i<60));
  }
};
