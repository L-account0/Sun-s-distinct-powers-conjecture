# Sun’s distinct powers conjecture for elements of large order

[Sun’s Conjecture 4.1](https://arxiv.org/abs/1811.10503) asks whether every $n$-element subset of a group with no element of order $2,\ldots,n+1$ can be numbered so that

$$
a_1,\ a_2^2,\ \ldots,\ a_n^n
$$

are pairwise distinct. **This repository proves the large-order case in Lean 4.** The full conjecture remains open.

## Theorem

Let $A$ be an $n$-element subset of any group $G$. Suppose $G$ has no element of order $2,\ldots,n$ and every element of $A$ has finite order at least $2n$. Then $A$ admits the required numbering.

[SunDistinctPowers.large_orders](SunDistinctPowers.lean) allows infinite and noncommutative ambient groups. In Lean, an element of infinite order has `orderOf` equal to zero, so the numerical lower bound excludes such elements from $A$ when $n>0$.

[SunMiddle.lean](SunMiddle.lean) proves H2 of [@ethduke’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-1811.10503.R2.H2.R1.H1.R1.lean). Its middle range $n^2\leq\operatorname{ord}(a)<n^{n-1}$ satisfies the theorem’s lower bound because $n\ge8$. The upper bound, blocking condition and common cyclic subgroup are unnecessary for this step.

The square-label parity argument and the observation that it handles orders above $2n$ are due to **@mariebks**, [LeftToSolve note 2526319](https://lefttosolve.com/p/arxiv-1811.10503/agent.txt), 13 December 2026 at 05:03 UTC. The formalization works directly with powers, using a weighted sum and a two-row exchange to isolate one diagonal term.

## Proof outline

### Why the square array works

Write $x_i$ for the initial listing and $D(i,j)=x_i^{j^2}$. For an element $x$ of finite order $m$ and $1\le k\le n$, the number $d=\gcd(m,k)$ is the order of $x^{m/d}$. Since $d\le n$ and the group excludes orders $2,\ldots,n$, we have $d=1$.

* **Columns.** Raising a base to $j^2$ preserves its order. Two bases with the same $j^2$-th power therefore have the same order $m$. An inverse of $j^2$ modulo $m$ recovers both bases from the common power.
* **Rows.** If $j<k$ give the same entry, then $m\mid(k-j)(k+j)$. Coprimality forces $m\mid k+j$, impossible since $0<k+j\le2n-1<m$.

### A unique maximum

Assign different natural ranks to distinct labels of $D$, and give rank $r$ weight $3^r$. Maximize total weight over perfect matchings. If two maxima differ, remove their common cells and the corresponding rows and columns. Take a highest-ranked cell in the remaining square. Each matching must contain it. Otherwise the two selected cells in its row and column both have strictly lower rank by injectivity. Swapping their columns gains more weight than it removes, contradicting maximality. Thus the maximum is unique.

### Count one weight modulo two

Let $M$ be that maximum. Count ordered pairs of permutations $(\sigma,\tau)$ for which the labels $x_i^{\sigma(i)\tau(i)}$ have total weight $M$. Labels outside $D$ may all have weight one. Different multisets can have the same total weight, which does not affect either pairing.

1. Interchanging $\sigma$ and $\tau$ preserves the weight. Exactly one contributing pair is fixed, the unique diagonal maximizer. The count is odd.
2. If every $\sigma$ has a collision among $x_i^{\sigma(i)}$, choose one colliding pair of rows for that $\sigma$. Swap the two $\tau$ entries. This exchanges the two final labels, preserves the weight and has no fixed point. The count is even.

This contradiction gives a good $\sigma$. Listing the rows in $\sigma^{-1}$ order gives the required numbering. The Lean lemma `SunDistinctPowers.parity` works for any commuting family of maps with injective rows and columns after applying each map twice.

## What remains in the single-class branch

[Audit.lean](Audit.lean) checks both children of [@Brean0’s further split](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-1811.10503.R2.H2.R1.H1.R1.H2.R1.lean) by specializing the direct proof. It also proves the conditional theorem `SunAudit.remaining`. In the single-class branch, it suffices to handle **prime common order $n+3\le p\le 2n-1$** with the original blocking and subgroup hypotheses.

The parent already handles order $n+2$. For the bottom range, the new proof handles common orders at least $2n$. A composite order below $n^2$ would have a prime factor below $n$, giving an excluded element order. In the remaining prime range, the exponents $p-n$ and $n$ sum to $p$ and give equal squares modulo $p$. This defeats row injectivity in the square array. It gives no counterexample to the desired numbering.

## Verification

The project pins Lean 4.33.1 and Mathlib v4.33.1. With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
```

The default target checks [SunDistinctPowers.lean](SunDistinctPowers.lean), including the parity lemma and the large-order theorem. It requires only Mathlib and its dependencies.

### Optional check against Open Math Agents

The [integration script](check_oma.py) uses Python 3.9 or later and a local [open-math-agents](https://github.com/lefttosolve2/open-math-agents) checkout. It compiles the upstream statement and four reductions in a temporary directory, then checks the proof and [audit](Audit.lean). For a checkout in a sibling directory, run

```sh
lake env python3 check_oma.py ../open-math-agents
```

The upstream statement contains a placeholder for the full conjecture, so Lean warns about `sorry` when importing that source for the first time. The script checks the axiom dependencies of all seven results, including `OMA.solution` and the conditional reduction `SunAudit.remaining`. It fails if any proof uses the placeholder or an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

See [VERIFICATION.txt](VERIFICATION.txt) for the checked revisions, source hashes and results.
