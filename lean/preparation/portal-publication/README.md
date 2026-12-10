# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Muney’s Conjecture 30 on maximum Gilbreath extension width

## Original statement

    For every integer $n\ge 2$, is $U_n\in\mathcal G_n$ with $|K_{U_n}|=2^{n-1}+1$, and does every $S\in\mathcal G_n$ satisfy $|K_S|\le 2^{n-1}+1$ with equality only when $S=U_n$?

## Source or original work

    Leila Muney, Holes in Valid-Extension Sets of Finite Gilbreath Sequences, arXiv:2606.23721v2, 16 July 2026. §12, Conjecture 30 (Maximum width), p. 24, restated in §16, item (1), p. 29.

## Definitions and assumptions

    For an integer sequence $S=(s_1,\ldots,s_n)$, form its difference triangle by setting $s_a^{(0)}=s_a$ and $s_a^{(b)}=\lvert s_{a+1}^{(b-1)}-s_a^{(b-1)}\rvert$ for $1\le b\le n-1$ and $1\le a\le n-b$. The sequence is Gilbreath if $s_1^{(b)}=1$ for every $1\le b\le n-1$. Let $\mathcal G_n$ be the set of strictly increasing Gilbreath integer sequences of length $n$ with $(s_1,s_2)=(2,3)$. For $S\in\mathcal G_n$, put $K_S=\{k\in\mathbb Z:(s_1,\ldots,s_n,k)\text{ is Gilbreath}\}$. The appended value $k$ ranges over all integers. Corollary 3 gives finiteness of $K_S$. The doubling sequence is $U_n=(2^{i-1}+1)_{i=1}^n$.
