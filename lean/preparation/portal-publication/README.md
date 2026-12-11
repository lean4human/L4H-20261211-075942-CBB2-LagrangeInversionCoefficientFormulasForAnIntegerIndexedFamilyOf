# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lagrange-inversion coefficient formulas for an integer-indexed family of inverse series

## Original statement

    For an integer $r$ let $f_r(t)=t((1-t^2)^r-t)$ (for $r<0$, $(1-t^2)^r$ is the $|r|$-th power of the formal reciprocal of $1-t^2$), let $U_r$ be its inverse with $U_r(0)=0$, $f_r(U_r)=x$, and write $U_r(x)/x=\sum_{n\ge0}a_n^{(r)}x^n$. Here $\binom bk=b(b-1)\cdots(b-k+1)/k!$ for any integer $b$ and $\binom b0=1$. Then for all $n\ge0$, $s\ge1$: $[x^n](U_r/x)^s=\frac{s}{n+s}\sum_{k=0}^{\lfloor n/2\rfloor}\binom{2n+s-2k-1}{n-2k}(-1)^k\binom{-r(2n+s-2k)}{k}$. For $r\ge1$ and all $n$: $a_n^{(r)}=\frac1{n+1}\sum_{k=0}^{\lfloor n/2\rfloor}\binom{2n-2k}{n}\binom{r(2n-2k+1)+k-1}{k}$. All $a_n^{(r)}$ are integers, and strictly positive when $r\ge0$. Every $U_r/x$ is algebraic (a root of a nonzero polynomial in $\mathbb{Q}[x][Y]$) and D-finite.

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    $r$ any integer; $s\ge1$ for the power formula; $r\ge1$ for the second formula; $r\ge0$ for positivity.
