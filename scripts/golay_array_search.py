"""Binary Golay array pairs of size s x t among the Golay sequence pairs of length L = st.

Merging the two sides (`golayBox_merge`, proved) turns an s x t Golay array pair into a Golay sequence pair of
length st, with A(x, y) = a(x + s y). So the s x t pairs are found exactly by enumerating all Golay pairs of length
L and testing each for the array condition. Sequences are screened by |a^(w)|^2 <= 2L on a 64-point grid (a
necessary condition), then paired by exact aperiodic autocorrelations.
Usage: python golay_array_search.py L SxT [SxT ...], e.g. 26 2x13 13x2 (about 40 s at L = 26).
"""
import numpy as np, time, sys
L=int(sys.argv[1]); M=64; t0=time.time()
keep=[]
bits=np.arange(L)
for c in range(max(1,2**L//2**20)):
    idx=np.arange(c*2**20,min(2**L,(c+1)*2**20),dtype=np.int64)
    a=((idx[:,None]>>bits)&1)*2-1
    P=np.abs(np.fft.fft(a,M,axis=1))**2
    ok=P.max(1)<=2*L+1e-6
    keep.append(a[ok])
A=np.concatenate(keep); print('candidates',len(A),f'{time.time()-t0:.0f}s',flush=True)
# exact aperiodic autocorrelations
C=np.stack([ (A[:,:L-k]*A[:,k:]).sum(1) for k in range(1,L)],1)
keys={}
for i,c in enumerate(C): keys.setdefault(c.tobytes(),[]).append(i)
pairs=[(i,j) for i,c in enumerate(C) for j in keys.get((-c).tobytes(),[])]
print('golay pairs (ordered)',len(pairs),flush=True)
def arr_ok(a,b,s,t):
    X=a.reshape(t,s).T; Y=b.reshape(t,s).T   # merge: p = x + s*y
    for u in range(-(s-1),s):
        for v in range(-(t-1),t):
            if u==0 and v==0: continue
            tot=0
            for Z in (X,Y):
                for x in range(s):
                    for y in range(t):
                        if 0<=x+u<s and 0<=y+v<t: tot+=Z[x,y]*Z[x+u,y+v]
            if tot: return False
    return True
for s,t in [tuple(map(int,x.split("x"))) for x in sys.argv[2:]]:
    n=sum(arr_ok(A[i],A[j],s,t) for i,j in pairs)
    print(s,'x',t,'array pairs among merged Golay pairs:',n,flush=True)
