# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 2.2 for Unshifted Motzkin Hankel Determinants

## Original statement

    Let $M_{\ell,k}(a,b)$ be the sum of the weights of all Motzkin paths from $(0,0)$ to $(\ell,k)$ that stay at nonnegative heights. Each unit up-step and down-step has weight $1$. Each horizontal step has weight $b$ at height $0$ and weight $a$ at every positive height. A path has the product of its step weights.
    
    For $k>0$ and $n\ge 0$, define the unshifted Hankel determinant
    $$d_0^{(k)}(n,a,b)=\det\bigl(M_{i+j,k}(a,b)\bigr)_{0\le i,j<n}.$$
    Is the identity
    $$d_0^{(k)}(n,t+s,s)=d_0^{(k)}(n,t,0)$$
    valid for every such $k,n$ and all weight parameters $t,s$?

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022), §2, Conjecture 2.2, equation (2.4), p. 9.

## Definitions and assumptions

    The length $\ell$, height $k$ and size $n$ are integers with $\ell\ge 0$, $k>0$ and $n\ge 0$. The path weights satisfy $M_{0,0}=1$, $M_{0,k}=0$ for $k>0$, and $M_{\ell,h}=0$ for $h<0$. The empty determinant is $1$. The identity is in $\mathbb Z[t,s]$ for independent formal parameters $t,s$, so it applies under any specialization of these weights.
