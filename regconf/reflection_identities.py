"""Certificate identities for the reflected order-four exclusion."""
import sympy as s


def main():
    t,U,V,a,u=s.symbols('t U V a u')
    tau=2*t/(1-t*t)
    p=(t*t-1)/2
    h=-t
    A=tau*tau*(1-p)+p
    B=h*tau*(2-p)
    f=U**3+A*U**2+B*U+h*h
    D=h*h+2*tau*h*U-U*U
    doubling=s.diff(f,U)**2-4*f*(A+2*U+1)
    assert s.cancel(doubling + D*(U*U*t*t-U*U+4*U+t**4+t*t-2)/(t*t-1))==0
    assert s.rem(1-(t-2*V)**2+2*(V-t)**2,V*V-(1+t*t)/2,V)==0
    tau0=(a-1/a)/2
    x=(a*a*u*u-1)/(a*(1+u*u))
    y=(tau0-x)/(1+tau0*x)
    assert s.cancel((1+a*y)/(a*a*(1-y/a)) - 1/(a*a*u*u))==0
    print('Zero-pair reflection, order-four doubling factor and negative diagonal product constant verified.')


if __name__=='__main__':
    main()
