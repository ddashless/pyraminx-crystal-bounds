# second look at the model: build the solid in space, turn layers by real rotations, compare with dumpmv
import numpy as np, subprocess, itertools
from geo import corners,edges,nb
phi=(1+5**.5)/2
V=[np.array(p,float) for s in (1,-1) for t in (phi,-phi) for p in ((0,s,t),(s,t,0),(t,0,s))]
# order icosahedron vertices to match face labels
def adjm(a,b): return abs(np.linalg.norm(a-b)-2)<1e-6
lab=[None]*12;lab[0]=0;lab[1]=next(i for i in range(12) if adjm(V[0],V[i]))
def ring(v): return [i for i in range(12) if adjm(V[v],V[i])]
# search labelling
def rec(k,l):
    if k==12: yield l;return
    for i in range(12):
        if i in l: continue
        if all((j in nb[k])==adjm(V[l[j]],V[i]) for j in range(k)): yield from rec(k+1,l+[i])
best=None
for l in rec(1,[0]):
    W=[V[i] for i in l]
    if np.linalg.det(np.array([W[0],W[1],W[2]]))>0: best=W;break
W=[w/np.linalg.norm(w) for w in best]
f3=[]
for a in range(12):
    for k in range(5):
        b=nb[a][k];c=nb[a][(k+1)%5]
        if a<b and a<c:f3.append((a,b,c))
f2=[(a,b) for a in range(12) for b in nb[a] if a<b]
def cen(p): return sum(W[i] for i in p)/np.linalg.norm(sum(W[i] for i in p))
# cut plane: through the layer boundary; layer = pieces with centre on F's side of the plane that cuts edges at one end
# sticker = (piece centre, face normal)
S=[];
for p in f3:
    for k in range(3): S.append((cen(p),W[p[k]]))
for p in f2:
    for k in range(2): S.append((cen(p),W[p[k]]))
def rot(ax,t):
    K=np.array([[0,-ax[2],ax[1]],[ax[2],0,-ax[0]],[-ax[1],ax[0],0]]);return np.eye(3)+np.sin(t)*K+(1-np.cos(t))*K@K
def find(c,n):
    r=[i for i,(a,b) in enumerate(S) if np.linalg.norm(a-c)+np.linalg.norm(b-n)<1e-6];assert len(r)==1;return r[0]
mv=[list(map(int,l.split())) for l in subprocess.run(['./dumpmv'],capture_output=True,text=True).stdout.splitlines()]
ct=sorted({round(float(cen(p)@W[0]),4) for p in f3}),sorted({round(float(cen(p)@W[0]),4) for p in f2});print(ct)
sgn=set()
for F in range(12):
    R=rot(W[F],2*np.pi/5)
    inl=[ (c@W[F]>0.7) if i<60 else (c@W[F]>0.3) for i,(c,n) in enumerate(S)]
    assert sum(inl)==15+20
    full=[find(R@c,R@n) for c,n in S]
    full_inv=[0]*120
    for i,x in enumerate(full): full_inv[x]=i
    fixed=57 # corner {9,10,11}
    for s in (1,-1):
        g=full if s==1 else full_inv;gi=full_inv if s==1 else full
        p=[(i if inl[i] else gi[i]) if inl[3*19] else (g[i] if inl[i] else i) for i in range(120)]
        if p==mv[4*F]: sgn.add(s);break
    else: raise SystemExit('face %d differs'%F)
print('all 12 faces match a real solid, turn sense',sgn)
