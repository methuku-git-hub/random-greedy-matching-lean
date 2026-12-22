# On the number of uncovered vertices of a random greedy matching

**Paper authors** — Dong Yeap Kang, Yongjin Lee and Abhishek Methuku.

[Paper page and abstract](https://methuku-git-hub.github.io/papers/random-greedy-matching/) · [PALOMAR-2026-12-21-000084 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000084&version=1)

This Lean 4 formalisation proves **Theorem 1.4** in full and derives **Theorems 1.2 and 1.3 and Corollary 1.5** from it. The [statements](Challenge.lean), [proofs](Solution.lean) and [comparison with the manuscript](STATEMENT_COMPARISON.md) use the numbering in the revised paper.

## Paper abstract

Let $k\ge3$ be fixed and let $H$ be a $D$-regular linear $k$-uniform hypergraph on $n$ vertices, where $D\ge1$. Choose a uniformly random ordering of the edges of $H$. Starting with the empty matching, scan the edges one by one in this order, adding each edge to the matching if and only if it is disjoint from all edges already in the matching.

We prove that the expected number of vertices left uncovered by this matching is $O(nD^{-1/(k-1)})$. This proves a conjecture of Alon, Kim and Spencer (1997) in a stronger form, removing the polylogarithmic factor in $n$ from their conjectured bound.

We also show that, with high probability as $D\to\infty$, the matching covers all but $O(nD^{-1/(k-1)})$ vertices. This establishes the upper bound in a conjecture of Grable (1997). A result of Keevash (2026) shows that these estimates are sharp up to constant factors for every $k\ge3$.

More generally, let $H$ be a $D$-regular $k$-uniform multi-hypergraph on $n$ vertices with maximum codegree $\Lambda$, where we allow repeated edges and count each copy separately. The number of vertices left uncovered is $O(n(\Lambda/D)^{1/(k-1)})$ in expectation and, as $D/\Lambda\to\infty$, with high probability.

## The weighted theorem

**Theorem 1.4.** Fix an integer $k\ge 3$. Give each edge $e$ of a $k$-uniform hypergraph on $n$ vertices a positive real weight $\lambda_e$. Suppose that the total weight through each vertex is the same real number $D\ge1$ and that the total weight through each pair of distinct vertices is at most one.

At each step choose an available edge with probability proportional to its weight. Add it to the matching and discard every edge meeting it. Let $U$ count the vertices left uncovered when no edge remains. There are constants $K_k,C_k>0$, depending only on $k$, such that

$$
\mathbb E U\le K_k nD^{-1/(k-1)}
$$

and, for $D>e$,

$$
\mathbb{P}\left(U>K_k nD^{-1/(k-1)}\right)
\le \frac{C_k}{\log\log D}.
$$

Both logarithms are natural. The same $K_k$ works in both bounds.

## How the four results fit together

[`Greedy.weighted`](Solution.lean#L13) proves the existence of the constants and the two bounds. The only hypothesis on the theorem itself is $k\ge3$. The definition [`Weighted`](Greedy/Statements.lean#L13) spells out the quantifiers over hypergraphs, weights and degrees.

```lean
theorem weighted (k : ℕ) (hk : 3 ≤ k) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ Weighted k K C
```

Given `hk : 3 ≤ k`, take `K`, `C` and the proof `h : Weighted k K C` from `Greedy.weighted k hk`. Then `Greedy.mean hk h`, `Greedy.probability hk h` and `Greedy.codegree h` give the three deductions with the same constants.

| Paper result | Lean proof | Deduction |
| --- | --- | --- |
| Theorem 1.2 | [`Greedy.mean`](Solution.lean#L20) | Give every edge weight one. Linearity bounds pair codegrees by one, so part (i) gives the expectation bound. |
| Theorem 1.3 | [`Greedy.probability`](Solution.lean#L28) | Use the same weights in part (ii). An integer $D\ge3$ satisfies $D>e$. |
| Corollary 1.5 | [`Greedy.codegree`](Solution.lean#L38) | In a $D_0$-regular multihypergraph of maximum codegree $\Lambda>0$, give every copy weight $1/\Lambda$. Both conclusions hold with $D=D_0/\Lambda$. |

In the corollary a support of multiplicity $m$ has weight $m/\Lambda$. At each step the common factor $1/\Lambda$ cancels, so choosing a support with this weight gives exactly the law of uniform choice among the available copies. [`Greedy.payoff_scale`](Greedy/Statements.lean) proves invariance under rescaling for every terminal payoff.

## Proof guide

- [Game](Greedy/Game.lean) defines the finite recursion and proves a backward comparison principle. [Incidence](Greedy/Incidence.lean) controls losses in weighted degrees.
- For $k\ge4$, [Quadratic](Greedy/Quadratic.lean) gives the expectation estimate and [Large](Greedy/Large.lean) controls the upper tail.
- For triples, [Convex](Greedy/Convex.lean) through [Bound](Greedy/Bound.lean) establish the expectation estimate using a nonlinear potential and counts of pairs of two-step walks.
- The probability argument for triples combines three time intervals. [Polynomial](Greedy/Polynomial.lean) and [Average](Greedy/Average.lean) control the initial degree fluctuations. [Middle](Greedy/Middle.lean) and [Late](Greedy/Late.lean) handle the subsequent intervals. [Triple](Greedy/Triple.lean) combines the estimates and evaluates them at the initial state.

## Reproduce the checks

This repository contains the entire proof. The only direct library dependency is Mathlib. Lean 4.35.0 and the Mathlib revision are pinned. Run the following commands from the repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean --stdin <<'EOF'
import Solution
#print axioms Greedy.weighted
#print axioms Greedy.mean
#print axioms Greedy.probability
#print axioms Greedy.codegree
EOF
```

Each proof uses only `propext`, `Classical.choice` and `Quot.sound`. The four `sorry` placeholders are confined to the independent [Challenge](Challenge.lean). The solution has no dependency on it. The [Comparator configuration](comparator.json) selects all four theorems together. [Palomar preflight](https://github.com/methuku-git-hub/random-greedy-matching-lean/actions/workflows/palomar.yml) runs on pushes to the main branch. Public registration requires a separate decision.

## Credits

Abhishek Methuku directed the formalisation. OpenAI Codex (GPT-6) adapted the proof and developed the Lean code. A Python search with SciPy supplied candidate coefficients for a polynomial identity. Lean verifies the identity and all inequalities. The [metadata](formalization.yaml) records the project history and review status. The code is available under the [Apache License 2.0](LICENSE).
