# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do all sufficiently large cycle lengths occur? (Vasilyev’s Question 7.2)

## Original statement

    Is there a positive integer $L$ such that for every integer $\ell\ge L$ there are a set $S\subseteq P$ and a point $x\in P$ whose least positive period under $T_S$ is $\ell$? The set $S$ and the point $x$ may depend on $\ell$.

## Source or original work

    Oleg Vasilyev, Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph, arXiv:2611.20344v2 (18 November 2026). §7, Question 7.2 under “Cycles,” printed and PDF p. 32. The clause “Is every large ℓ a cycle length”. §1.1, Definition 1.1, equation (1.1) and the paragraph beginning “An orbit of a map,” printed and PDF p. 2. The positive integer domain is introduced at the end of p. 1.

## Definitions and assumptions

    Let $P=\{1,2,3,\ldots\}$. Define $U,D\colon P\to P$ and, for each $S\subseteq P$, the map $T_S\colon P\to P$ by the following equations.
    $$
    U(x)=\left\lceil\frac{3x}{2}\right\rceil,\qquad D(x)=\left\lceil\frac{x}{2}\right\rceil.
    $$
    $$
    T_S(x)=
    \begin{cases}
    U(x) & x\in S,\\
    D(x) & x\notin S.
    \end{cases}
    $$
    Write $T_S^k$ for the $k$-fold iterate, with $T_S^0$ the identity. A positive integer $\ell$ is the least positive period of $x\in P$ precisely when the following conditions hold.
    $$
    T_S^\ell(x)=x,\qquad
    \forall k\in P,\ \bigl(k<\ell\ \Longrightarrow\ T_S^k(x)\ne x\bigr).
    $$
