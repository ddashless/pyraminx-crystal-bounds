# Pyraminx Crystal model. Faces 0..11 (0 top, 1-5 upper, 6-10 lower, 11 bottom). Sticker points: corner (f,{f,g,h}), edge (f,g).
from math import log10,factorial
import itertools
def nbs():
    U=lambda i:1+i%5
    L=lambda i:6+i%5
    nb=[None]*12
    nb[0]=[U(i) for i in range(5)]
    nb[11]=[L(4-i) for i in range(5)]
    for i in range(5):
        nb[U(i)]=[0,U(i-1),L(i),L(i+1),U(i+1)]
        nb[L(i)]=[11,L(i+1),U(i),U(i-1),L(i-1)]
    return nb
nb=nbs()
corners=sorted({tuple(sorted((a,nb[a][k],nb[a][(k+1)%5]))) for a in range(12) for k in range(5)})
edges=sorted({tuple(sorted((a,b))) for a in range(12) for b in nb[a]})
pieces=corners+edges
cl=[set(p) for p in corners]
def layer(p,F):
    return F in p or (len(p)==2 and all(x in nb[F] for x in p))
touch=[[F for F in range(12) if layer(p,F)] for p in pieces]
def lsize(nc,ne):
    r=0
    if nc>1:r+=log10(factorial(nc)/2)+(nc-1)*log10(3)
    if ne>1:r+=log10(factorial(ne)/2)+(ne-1)*log10(2)
    return r
def moved(T):
    m=[any(F in T for F in t) for t in touch]
    return sum(m[:20]),sum(m[20:])
if __name__=='__main__':
    assert len(corners)==20 and len(edges)==30
    assert all(len(t)==3 for t in touch[:20]) and all(len(t)==4 for t in touch[20:])
    seen={}
    for k in range(1,13):
        s={}
        for T in itertools.combinations(range(12),k):
            m=moved(T);s.setdefault((round(lsize(*m),2),m),T)
        print(k,[(a,b,s[(a,b)]) for a,b in sorted(s)][:4])
    print(lsize(19,30)+log10(3)-0*1, lsize(20,30)-log10(60))
