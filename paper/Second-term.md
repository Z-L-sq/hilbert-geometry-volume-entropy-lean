# The second term for two orthogonal disks

This supplement refines the four-dimensional estimate on page 5 of the [research note](Hilbert-Measure.pdf). The Hilbert ball is centered at the origin, the volume is Busemann volume and the Hilbert distance uses half the logarithm of the cross ratio.

## A second expression for the weight

Let $N$ be a norm on $\mathbb R^n$ and $N(p)<1$. Write $\lambda(v)$ for the nonnegative solution of $N(\lambda p+v)=\lambda$, and $F_p(v)=(\lambda(v)+\lambda(-v))/2$. Put $f_p(w)=(N(p+w)+N(p-w))/2$. Consider the set of pairs $(w,t)$ satisfying

$$
N(p+w)<1+t,\qquad N(p-w)<1-t.
$$

For fixed $w$ the interval in $t$ has length $2(1-f_p(w))_+$. At fixed $t$, translate by $v=w-tp$. The inequalities become $\lambda(v)<1+t$ and $\lambda(-v)<1-t$, so the new fibers have length $2(1-F_p(v))_+$. Tonelli's theorem and homogeneity of $F_p$ give the [tangent-ball identity](../HilbertAudit/Fubini.lean)

$$
\operatorname{vol}\{v:F_p(v)<1\}=(n+1)\int_{\mathbb R^n}(1-f_p(w))_+\,dw.
$$

Now take $N(z)=\|z_1\|_2+\|z_2\|_2$ and $t_i=\|p_i\|_2>0$. With $h=1-t_1-t_2$, the elliptical coordinates of the note give $1-f_p(w)=h(1-x-y)$. Integrating the two angles gives the following form of the weight in the note, with parameters $u=h/t_1$, $v=h/t_2$.

$$
W(u,v)=5\int_{\substack{x,y>0\\ x+y<1}}
\frac{(1-x-y)A(ux)A(vy)}{\sqrt{xy}}\,dx\,dy,\qquad
A(z)=\frac{1+4z+2z^2}{\sqrt{1+z/2}}.
$$

Define $G=1/W$, $a=h/(1-h)$ and

$$
I(h)=\int_0^1 G(a/s,a/(1-s))\frac{ds}{\sqrt{s(1-s)}}.
$$

We use $W(0,0)=5\pi/2$ and $I(0)=2/5$. By dominated convergence the continuous extension at the other endpoint is $I(1)=0$.

## The boundary contribution

Put $f(u)=G(0,0)-G(u,0)$ and

$$
\kappa=\int_0^\infty f(u)u^{-3/2}\,du.
$$

The function $A$ is strictly increasing on the nonnegative axis. Both $|A'|$ and $|A''|$ are bounded by a constant times $A$, as follows by differentiation. On a compact parameter rectangle the differentiated integrands have an integrable majorant. Thus each first or second derivative of $W$ has absolute value bounded by a constant times $W$. Since $W\ge W(0,0)>0$, the function $G$ and its first and second derivatives are bounded globally. It follows that $0<f(u)\le C\min(1,u)$ for $u>0$ and $0<\kappa<\infty$.

Write $m(u)=\min(1,u)$. Symmetry and the mixed derivative estimate imply

$$
G(0,0)-G(u,v)=f(u)+f(v)+O(m(u)m(v)).
$$

For $u,v\le1$ integrate the mixed derivative on the rectangle. If only one variable is small, apply the first derivative bound in that variable. If both are large use boundedness. On $0<s\le1/2$, we have $m(a/(1-s))\le 2a$, while the integral of $m(a/s)$ against the weight is $O(\sqrt a)$ by splitting at $s=a$. The other half is symmetric. The integrated mixed error is therefore $O(a^{3/2})$.

Set $g(y)=f(y)/y$ and $g(0)=f'(0)$. The derivative bounds above give $|g'(y)|\le C/(1+y)$. Near zero use $g(y)=\int_0^1 f'(ty)\,dt$. For large arguments differentiate the quotient directly. Substituting $s=a/(a+t^2)$ yields

$$
\int_0^1\frac{f(a/s)}{\sqrt{s(1-s)}}\,ds
=2\sqrt a\int_0^\infty g(a+t^2)\,dt
=\kappa\sqrt a+O(a^{3/2}).
$$

The last error follows by integrating $Ca/(1+t^2)$, and $2\int_0^\infty g(t^2)\,dt=\kappa$. Both marginals together give

$$
I(h)=\frac25-2\kappa\sqrt h+O(h^{3/2}).
$$

## Radial integration

Let $H=2/(e^{2R}+1)$. In the identity

$$
\mu_{K_2}(B_H(0,R))=4\pi^2\int_H^1 I(h)h^{-2}\,dh
$$

the error after subtracting the two terms of $I(h)$ from the integrand numerator is $O(h^{-1/2})$ after division by $h^2$. Its integral has a finite limit and the missing tail is $O(\sqrt H)$. Thus for a constant $C$,

$$
\mu_{K_2}(B_H(0,R))=\frac{4\pi^2}{5}e^{2R}
-8\sqrt2\,\pi^2\kappa e^R+C+O(e^{-R}).
$$

In particular the first remainder is of exact order $e^R$. The [numerical check](../numerics.py) gives $\kappa\approx0.3291691821$. Its strict positivity follows from the integral. The [Lean proof of the radial estimate](../HilbertAudit/Remainder.lean) uses the bound for $I$ as a hypothesis. The preceding boundary argument is a written proof.
