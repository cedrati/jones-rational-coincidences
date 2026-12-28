import random
from lib import *
from flint import fmpq_poly, fmpz_poly
q=fmpz_poly([0,1]); one=fmpz_poly([1])
random.seed(3); ok=0
for it in range(500):
    dx=[random.randint(2,5) for _ in range(random.randint(1,5))]
    dy=[random.randint(2,5) for _ in range(random.randint(1,5))]
    k=random.randint(1,6)
    # X = prod M(dx) ; middle T^k then S_q then prod M(dy): i.e. digit k inserted: X M(k) Yr
    X=mat(dx); Yr=mat(dy); W=mat(dx+[k]+dy)
    # Y = S_q*Yr, scaled by q: first column (R_Y,S_Y)=(-Yr10, q*Yr00)
    RY=-Yr[1][0]; SY=q*Yr[0][0]; SX=X[1][0]; DX=X[1][1]
    Jc=SY+(q-one)*RY; Jr=SX+(one-q)*DX
    lhs=W[1][0]*(q-one)*q   # scaled by q (Y scaled)
    rhs=q**k*SX*Jc-Jr*SY
    ok+= lhs==rhs
print("slot formula exact on",ok,"/ 500")
