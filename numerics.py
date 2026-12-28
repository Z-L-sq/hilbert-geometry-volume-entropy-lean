"""Floating-point sanity checks only. Run with Python, NumPy and SciPy."""
import numpy as np
import scipy
from scipy.special import roots_legendre, roots_jacobi, ndtri
from scipy.stats import qmc
from numpy import pi

print("NumPy",np.__version__,"SciPy",scipy.__version__)
def rule(n,a,b):
    x,w=roots_legendre(n)
    return (b+a+(b-a)*x)/2,(b-a)*w/2

# A(u)-1 via rationalization to avoid subtracting two nearly equal numbers.
def increment(u):
    v=np.sqrt(1+u/2)
    return u*(4+2*u-0.5/(1+v))/v
def A(u): return 1+increment(u)
def B(u): return (3+2*u)/np.sqrt(1+u/2)

# The marginal of 5(1-x1-x2) / sqrt(x1*x2) is
# (20/3) x1^(-1/2) (1-x1)^(3/2).  W(0,0) = 5 pi/2.
def kappa(n):
    x,w=roots_jacobi(n,1.5,-0.5)
    x=(1+x)/2
    w=(20/3)*w/4 # (1/2)^(1 + 3/2 - 1/2)
    t,wt=rule(2*n,0,pi/2)
    y=np.tan(t)**2
    d=increment(y[:,None]*x)@w
    w0=5*pi/2
    assert abs(w.sum()-w0)<1e-11
    return np.dot(wt,2*d/(w0*(w0+d)*np.sin(t)**2))
for n in (40,80,160):
    kap=kappa(n)
    print(f"order {n:3d}  kappa={kap:.12f}  L={8*np.sqrt(2)*pi*pi*kap:.10f}")

# Quadrature for the two formulae on the simplex with weights x_i^(-1/2).
# sqrt(x1)=r cos(a), sqrt(x2)=r sin(a), weight after substitution 4r.
def setup(n):
    a,wa=rule(n,0,pi/2)
    r,wr=rule(n,0,1)
    w=(4*r*wr*wa[:,None]).ravel()
    x=(np.cos(a[:,None])*r).ravel()**2
    y=(np.sin(a[:,None])*r).ravel()**2
    def both(u,v):
        u=np.asarray(u)[...,None]*x
        v=np.asarray(v)[...,None]*y
        p=A(u)*A(v)
        std=((p+x*B(u)*A(v)+y*B(v)*A(u))*w).sum(axis=-1)
        shear=(p*(5*(1-x-y)*w)).sum(axis=-1)
        return std,shear
    return both

def direct(t1,t2,z):
    # Solve the two independent exit-time equations. The unit directions
    # are normalized Gaussian vectors from a scrambled Sobol rule.
    def ray(s):
        lo=np.zeros(len(z)); hi=np.full(len(z),np.sqrt(2)/(1-t1-t2))
        for _ in range(45):
            a=(lo+hi)/2
            v=np.hypot(a*t1+s*z[:,0],z[:,1])+np.hypot(a*t2+s*z[:,2],z[:,3])
            mask=v>a
            lo=np.where(mask,a,lo); hi=np.where(mask,hi,a)
        return (hi+lo)/2
    return np.mean((2/(ray(1)+ray(-1)))**4)

z=ndtri(qmc.Sobol(d=4,scramble=True,seed=314159).random_base2(17))
z/=np.linalg.norm(z,axis=1)[:,None]
both=setup(88)
print("base point      direct          Jacobian        shear          relative discrepancy")
for t1,t2 in ((.10,.20),(.25,.35),(.60,.15),(.04,.85)):
    h=1-t1-t2
    j,s=both(h/t1,h/t2)
    c=h*h*(t1*t2)**1.5
    d=direct(t1,t2,z)
    print(f"({t1:.2f},{t2:.2f})   {d:.11f}   {c*j:.11f}   {c*s:.11f}   {abs(d/(c*s)-1):.3g}")
    assert abs(j/s-1)<1e-10 and abs(d/(c*s)-1)<5e-4

# Check the square-root boundary correction.  s=sin^2 theta.  By symmetry,
# integrate on (0,pi/4) with factor four. Split near the narrow boundary layer.
both=setup(44)
for h in [0.04,0.01,0.0025,0.000625,0.00015625]:
    a=h/(1-h)
    I=0
    for l,r in [(0,np.sqrt(h)),(np.sqrt(h),pi/4)]:
        t,w=rule(120,l,r)
        W=both(a/np.sin(t)**2,a/np.cos(t)**2)[1]
        I+=4*np.dot(w,1/W)
    print(f"h={h:.8f}   (2/5-I)/(2 sqrt(h))={(.4-I)/(2*np.sqrt(h)):.9f}   residual/h^1.5={(I-.4+2*kap*np.sqrt(h))/h**1.5:.7f}")
