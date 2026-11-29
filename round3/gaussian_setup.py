"""Independent orbit-polynomial construction for the negative Gaussian U(3) block.
No claim of proving a K-group theorem. Exact integers and prime-field operations.
The coefficient model and Hecke normalization are external mathematical inputs.
"""
from __future__ import annotations
import itertools,math,json,argparse
from pathlib import Path
import numpy as np
PERMS=list(itertools.permutations(range(3)))
UNITS=((1,0),(-1,0),(0,1),(0,-1))
def zm(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def zc(x):return (x[0],-x[1])
def cv(v):return min(tuple(zm(u,z) for z in v) for u in UNITS)
def cm(M):return tuple(sorted(cv(r) for r in M))
def ip(v,w):
    z=[zm(x,zc(y)) for x,y in zip(v,w)]
    return tuple(sum(t[i] for t in z) for i in range(2))
def neighbors(q):
    n=q*q;b=math.isqrt(2*n)+2;by={}
    for a in range(-b,b+1):
        for c in range(-b,b+1):
            t=a*a+c*c
            if t<=n:by.setdefault(t,[]).append((a,c))
    vec=set()
    for i,vi in by.items():
        for j,vj in by.items():
            if n-i-j in by:
                for x in vi:
                    for y in vj:
                        for z in by[n-i-j]:vec.add(cv((x,y,z)))
    vec=sorted(vec);adj=[set() for _ in vec]
    for i,v in enumerate(vec):
        for j in range(i+1,len(vec)):
            if ip(v,vec[j])==(0,0):adj[i].add(j)
    mats=[]
    for i in range(len(vec)):
        for j in sorted(adj[i]):
            for k in sorted(adj[i]&adj[j]):
                M=(vec[i],vec[j],vec[k])
                if all(a%q==0 and b%q==0 for row in M for a,b in row):continue
                assert all(ip(M[r],M[s])==((n,0) if r==s else (0,0)) for r in range(3) for s in range(3))
                mats.append(M)
    assert len(mats)==q**4+q,(q,len(mats))
    keys={cm(M):M for M in mats};assert len(keys)==len(mats)
    seen=set();paired=[]
    for key,M in sorted(keys.items()):
        if key in seen:continue
        other=cm(tuple(tuple(zc(x) for x in row) for row in M))
        assert other in keys
        seen.add(key);seen.add(other);paired.append((1 if other==key else 2,M))
    assert sum(w for w,M in paired)==len(mats)
    return mats,paired

def basis(m):
    """Orbit differences on x.y=0; mathematical derivation in the report."""
    triples=[]
    for a in range(0,m+1,4):
        for b in range(-a,a+1,4):
            c=-a-b
            if b>=c>=-m and sum(max(t,0) for t in (a,b,c))<=m:triples.append((a,b,c))
    seeds=[];seen=set()
    for d in triples:
        if d in seen:continue
        dn=tuple(-x for x in d[::-1]);seen.add(d);seen.add(dn)
        K=m-sum(max(x,0) for x in d);adds=[]
        if d!=dn:
            if d[0]>d[1]>d[2]:adds=[(r,K-r,0) for r in range(K+1)]
            elif d[0]==d[1]:adds=[(s,s,K-2*s) for s in range(K//2+1)]
            else:adds=[(K-2*s,s,s) for s in range(K//2+1)]
        elif d!=(0,0,0):adds=[(s+1,K-2*s-1,s) for s in range((K+1)//2)]
        for add in adds:
            p=tuple(max(x,0)+r for x,r in zip(d,add));q=tuple(max(-x,0)+r for x,r in zip(d,add))
            assert sum(p)==sum(q)==m;seeds.append((p,q))
    mons=set();pairs=[]
    for p,q in seeds:
        pp=[]
        for perm in PERMS:
            a=tuple(p[i] for i in perm);b=tuple(q[i] for i in perm)
            mons.add(a);mons.add(b);pp.append((a,b))
        pairs.append(pp)
    mons=sorted(mons);idx={a:i for i,a in enumerate(mons)}
    pairs=[[(idx[a],idx[b]) for a,b in t] for t in pairs]
    return {'m':m,'monomials':mons,'pairs':pairs,'seeds':seeds,'dimension':len(seeds)}

def point_pool(minimum):
    R=4
    while True:
        pts=[]
        for x in itertools.combinations(range(1,R+1),3):
            if math.gcd(*x)!=1:continue
            for y0 in range(-R,R+1):
                if y0<=0:continue
                for y1 in range(-R,R+1):
                    if y1==0:continue
                    v=-(x[0]*y0+x[1]*y1)
                    if v%x[2]:continue
                    y2=v//x[2]
                    if not y2 or abs(y2)>R:continue
                    y=(y0,y1,y2)
                    if math.gcd(*y)!=1:continue
                    pts.append((x,y))
        pts.sort(key=lambda xy:(sum(t*t for t in xy[0])*sum(t*t for t in xy[1]),xy))
        if len(pts)>=minimum:return pts
        R+=1

def evaluate_mod(points,data,p):
    m=data['m'];xy=np.array(points,dtype=np.int64);N=len(points)
    powers=np.ones((2,3,m+1,N),dtype=np.int64)
    for t in range(2):
        for c in range(3):
            for j in range(1,m+1):powers[t,c,j]=(powers[t,c,j-1]*xy[:,t,c])%p
    a=np.array(data['monomials'],dtype=np.int64).T;vals=[]
    for t in range(2):vals.append(((powers[t,0,a[0]]*powers[t,1,a[1]])%p*powers[t,2,a[2]])%p)
    pair=np.array(data['pairs'],dtype=np.int64);out=np.zeros((data['dimension'],N),dtype=np.int64)
    for j in range(6):
        i,k=pair[:,j,0],pair[:,j,1]
        out=(out+vals[0][i]*vals[1][k]-vals[0][k]*vals[1][i])%p
    return out.T.copy()

def prepare(e,outdir):
    import ctypes
    outdir=Path(outdir);outdir.mkdir(exist_ok=True,parents=True)
    data=basis(e-1);d=data['dimension'];print('basis',e,d,len(data['monomials']),flush=True)
    pts=point_pool(3*d+100);p=1000003;E=evaluate_mod(pts,data,p)
    lib=ctypes.CDLL(str(Path(__file__).with_name('modular.so')))
    fn=lib.select_rows;fn.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_longlong,ctypes.c_void_p]
    selected=np.zeros(d,dtype=np.int32);rank=fn(E.ctypes.data,len(pts),d,p,selected.ctypes.data)
    assert rank==d,(rank,d,len(pts))
    points=[pts[int(j)] for j in selected]
    data['points']=points;data['rank_prime']=p;data['selected_indices']=[int(x) for x in selected]
    for q in [3]:
        mats,paired=neighbors(q);data[f'N{q}']=mats;data[f'N{q}_paired']=paired
        print('neighbors',q,len(mats),'conjugation reps',len(paired),flush=True)
    (outdir/'setup.json').write_text(json.dumps(data)+'\n')
    with open(outdir/'setup.txt','w') as f:
        print(data['m'],d,len(data['monomials']),file=f)
        for a in data['monomials']:print(*a,file=f)
        for row in data['pairs']:print(*(t for pair in row for t in pair),file=f)
        for x,y in points:print(*x,*y,file=f)
        for q in [3]:
            arr=data[f'N{q}_paired'];print(q,len(arr),file=f)
            for w,M in arr:print(w,*(v for row in M for pair in row for v in pair),file=f)
    with open(outdir/'setup.txt','a') as f: print(5,0,file=f)
    np.save(outdir/'E_selection_mod.npy',E[selected]);return data
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--e',type=int,default=62);p.add_argument('--out',default='e62');a=p.parse_args();prepare(a.e,a.out)
