# Run in the same directory as Thanh's original ext222.py and mach.py (Zenodo 25410610).
# Run without -O. The seven lines after the import use only the author's existing objects.
from ext222 import A, d, chi1, n0
A = A.astype('int64')
v = A @ (A @ d) - (A @ d) - d
for _ in range(6): v = A @ v
assert not v.any()
D = lambda t: sum(chi1[:t]) - 3*t//4
assert all(D(256*k) == D(128*k) + D(64*k) for k in range(1,n0+1))
assert D(128) != D(64) + D(32)

# Diagnostics and safety checks, outside the seven-line certificate.
import numpy as np
from ext222 import A as raw
assert (raw != A).nnz == 0 and np.all(A.sum(axis=1) == 2)
assert __debug__ and n0 == 50 and A.shape == (120,120)
assert np.issubdtype(v.dtype,np.signedinteger) and v.dtype.itemsize >= 4
assert sum(chi1) > 256*n0
print('matrix and range', A.shape, v.dtype, n0)
r=A@(A@d)-(A@d)-d
for m in range(7):
    print(m,'nonzeros', np.count_nonzero(r),'peak',max(abs(r)))
    r=A@r
print('small prefixes verified:',n0,'sharpness:',[D(i) for i in [32,64,128]])


