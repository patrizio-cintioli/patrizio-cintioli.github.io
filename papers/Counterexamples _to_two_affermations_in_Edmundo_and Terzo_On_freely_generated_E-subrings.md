# Counterexamples to two assertions in Edmundo and Terzo's *On freely generated E-subrings*

17 December 2026

## Abstract

This note gives elementary polynomial counterexamples to the injectivity assertions in Theorem 4.2 and Remark 4.3 of Edmundo and Terzo, *On freely generated E-subrings* (2009). Both assertions fail already on the ordinary polynomial subring of the free exponential ring. We also determine the polynomial kernel in the case of Theorem 4.2.

## 1. The complex two-generator assertion

Let $[X,Y]^E$ be the free exponential ring on two generators, containing $\mathbb Z[X,Y]$. Theorem 4.2 of [1, p. 696] asserts injectivity of the evaluation

$$
\psi_\tau:[X,Y]^E\longrightarrow(\mathbb C,\exp),\qquad
X\mapsto\tau,\quad Y\mapsto i\tau,
$$

under a non-definability assumption on $\tau\in\mathbb R$.

**Proposition 1.** For every $\tau\in\mathbb C$, the map $\psi_\tau$ is not injective. If $\tau$ is transcendental over $\mathbb Q$, then

$$
\ker(\psi_\tau|_{\mathbb Z[X,Y]})=(X^2+Y^2).
$$

**Proof.** The nonzero polynomial $X^2+Y^2$ satisfies $\tau^2+(i\tau)^2=0$. Now suppose that $\tau$ is transcendental and $F\in\mathbb Z[X,Y]$ satisfies $F(\tau,i\tau)=0$. Since $\tau$ is transcendental over $\mathbb Q(i)$, the polynomial $F(T,iT)$ over $\mathbb Q(i)$ is identically zero. Divide by the monic polynomial $Y^2+X^2$ in $\mathbb Z[X][Y]$ to obtain

$$
F(X,Y)=(Y^2+X^2)Q(X,Y)+A(X)Y+B(X)
$$

with $Q\in\mathbb Z[X,Y]$ and $A,B\in\mathbb Z[X]$. Setting $Y=iX$ gives $iXA(X)+B(X)=0$, whence $A=B=0$. $\square$

Thus the injectivity assertion in Theorem 4.2 fails already at the polynomial level, independently of Schanuel's conjecture.

## 2. The assertion in Remark 4.3

Remark 4.3 of [1, p. 696] claims an analogous injectivity result for $X\mapsto\alpha\tau$ and $Y\mapsto i\beta\tau$, where $\alpha,\beta$ are real algebraic numbers linearly independent over $\mathbb Q$.

**Proposition 2.** Let $\alpha,\beta\in\overline{\mathbb Q}\cap\mathbb R$ be nonzero. For every $\tau\in\mathbb C$, the evaluation

$$
\psi_{\alpha,\beta,\tau}:[X,Y]^E\longrightarrow(\mathbb C,\exp),\quad
X\mapsto\alpha\tau,\quad Y\mapsto i\beta\tau
$$

is not injective.

**Proof.** Set $\lambda=i\beta/\alpha$, an algebraic number. Choose a nonzero polynomial $m(T)=\sum_{j=0}^d c_jT^j\in\mathbb Z[T]$ with $m(\lambda)=0$, and homogenize:

$$
H(X,Y)=\sum_{j=0}^d c_j X^{d-j}Y^j\in\mathbb Z[X,Y].
$$

Then $H$ is nonzero and

$$
H(\alpha\tau,i\beta\tau)=(\alpha\tau)^d m(i\beta/\alpha)=0.
$$

Thus the evaluation has a nonzero polynomial in its kernel. $\square$

For instance, $\alpha=1$ and $\beta=\sqrt2$ meet the stated linear independence condition, while

$$
0\ne Y^2+2X^2\in\ker\psi_{1,\sqrt2,\tau}.
$$

**Scope.** These observations concern only Theorem 4.2 and Remark 4.3 of [1]. They make no claim about the truth of the real one-generator assertion in Theorems 1.1 and 4.1, or about the full exponential kernels.

## Reference

[1] M. J. Edmundo and G. Terzo, *On freely generated E-subrings*, **Journal of Pure and Applied Algebra** 213 (2009), no. 5, 690–697. [doi:10.1016/j.jpaa.2008.09.013](https://doi.org/10.1016/j.jpaa.2008.09.013).
