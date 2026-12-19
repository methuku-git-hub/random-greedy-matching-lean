# On the number of uncovered vertices of a random greedy matching

**Paper authors** — Dong Yeap Kang and Abhishek Methuku

This repository proves **Theorem 1.2** of the manuscript in Lean 4. See the [standalone statement](Challenge.lean), the [proof](Solution.lean) and the [comparison with the manuscript](STATEMENT_COMPARISON.md).

## Paper abstract

Let $k\ge 3$ be fixed and let $H$ be a $D$-regular linear $k$-uniform hypergraph on $n$ vertices, where $D\ge 1$. The random greedy matching algorithm considers the edges of $H$ in a uniformly random order and selects each edge that is disjoint from all previously selected edges. Let $U$ be the number of vertices left uncovered. We show that

$$
\mathbb E U\le K_k nD^{-1/(k-1)}
$$

for a constant $K_k$ depending only on $k$. This proves a conjecture of Alon, Kim and Spencer (1997) in a stronger form, removing the polylogarithmic factor $(\log n)^{O(1)}$ from their conjectured bound.

We also show that $U\le K_k nD^{-1/(k-1)}$ with high probability as $D\to\infty$. This establishes the upper bound in a conjecture of Grable (1997). A result of Keevash (2026) shows that these estimates are sharp up to constant factors for each $k\ge 3$.

More generally, let $H$ be a $D_0$-regular $k$-uniform hypergraph on $n$ vertices. We allow repeated edges and count each copy separately. Let $\Lambda>0$ be the maximum number of edges containing a pair of distinct vertices. The algorithm leaves at most $K_k n(\Lambda/D_0)^{1/(k-1)}$ vertices uncovered in expectation and, as $D_0/\Lambda\to\infty$, with high probability.

## The main theorem

The vertices left uncovered when the algorithm stops form the *leave*.

**Theorem 1.2.** For every integer $k\ge3$, there exists a constant $K_k$ such that for every $D$-regular linear $k$-uniform hypergraph $H$ on $n$ vertices with $D\ge1$, the random greedy matching algorithm on $H$ gives

$$
\mathbb E U\le K_k nD^{-1/(k-1)},
$$

where $U$ is the size of the leave.

### Exact Lean statement

In the namespace `Greedy`, [Theorem 1.2](Solution.lean#L11-L19) reads

```lean
theorem mean (k : ℕ) (hk : 3 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : Type) [DecidableEq α] (S : Finset α) (H : Family α)
      (D : ℕ), 1 ≤ D → UniformOn k S H → Linear H → (∀ i ∈ S, degree H i = D) →
      expectedLeave S H ≤ K * S.card * (D:ℝ)^(-1/((k:ℝ)-1)) := by
  rcases hk.eq_or_lt with he|h
  · subst k
    rw [show ((↑(3:ℕ):ℝ)-1) = 2 by norm_num]
    exact Triple.three_bound
  exact large_bound h
```

Here `S` is the vertex set, `S.card` is $n$ and [`expectedLeave S H`](Challenge.lean#L36-L45) is $\mathbb E U$. At each step the algorithm chooses an available edge uniformly at random, removes its vertices and discards all edges meeting it. The formalisation covers the expectation bound in the unweighted linear case. The high-probability estimate and the weighted extension are outside its scope.

## Proof guide

- [Game](Greedy/Game.lean) proves the recursion and a backward comparison principle. [Incidence](Greedy/Incidence.lean) counts degree losses.
- [Quadratic](Greedy/Quadratic.lean) handles $k\ge 4$ directly. A strict edge inequality lets the proof absorb squared jumps with a smaller power of the reference degree.
- For $k=3$, [Convex](Greedy/Convex.lean) proves the nonlinear edge inequality. [Flow](Greedy/Flow.lean), [Energy](Greedy/Energy.lean) and [Moments](Greedy/Moments.lean) separate the jumps from the continuous part of the degree deviation and bound the error terms.
- [Paths](Greedy/Paths.lean) and [Gamma](Greedy/Gamma.lean) count pairs of two-step walks. [Residual](Greedy/Residual.lean) and [Variation](Greedy/Variation.lean) use these counts to control the codegree matrix applied to the noise.
- [Bound](Greedy/Bound.lean) combines the estimates for triples. [Solution](Solution.lean) joins the two ranges of uniformity.

## Reproduce the check

Lean 4.35.0 and the Mathlib revision are pinned. From the repository root run

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The sole `sorry` is the intentional theorem placeholder in the independent Challenge. The solution does not import it. To inspect the theorem and its axiom dependencies, put the following lines in a separate Lean file and run `lake env lean` on that file.

```lean
import Solution
#check Greedy.mean
#print axioms Greedy.mean
```

The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The [Comparator configuration](comparator.json) selects this one theorem. The [Palomar preflight](https://github.com/methuku-git-hub/random-greedy-matching-lean/actions/workflows/palomar.yml) runs the reusable verification workflow. Registration is a separate step.

## Credits

Abhishek Methuku directed the formalisation. OpenAI Codex (GPT-6) developed the Lean proof from the manuscript, including the adaptations described in the comparison. A Python search supplied candidate polynomial coefficients. Lean checks the identity and its sign directly. See [formalization.yaml](formalization.yaml) for provenance. The code is released under the [Apache License 2.0](LICENSE).
