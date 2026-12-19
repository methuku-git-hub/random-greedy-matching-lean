# On the number of uncovered vertices of a random greedy matching

**Paper authors** — Dong Yeap Kang and Abhishek Methuku

This repository proves **Theorem 1.2** of the manuscript in Lean 4. See the [standalone statement](Challenge.lean), the [proof](Solution.lean) and the [comparison with the manuscript](STATEMENT_COMPARISON.md).

## Paper abstract

Let $k\ge 3$ be fixed and let $H$ be a $D$-regular linear $k$-uniform hypergraph on $n$ vertices, with $D\ge 1$. Consider the edges in a uniformly random order, selecting each edge disjoint from those already selected. If $U$ is the number of vertices left uncovered, we prove that

$$
\mathbb E U = O_k\!\left(nD^{-1/(k-1)}\right).
$$

This confirms a conjecture of Alon, Kim and Spencer without the polylogarithmic factor. For $k=3$, it gives a matching covering all but $O(n/\sqrt D)$ vertices. We also prove the same order of upper bound with high probability as $D\to\infty$, and extend both bounds to regular hypergraphs of higher codegree, allowing parallel edges.

## Formalised result

The theorem `Greedy.mean` proves the expectation bound above for every $k\ge 3$ and every integer $D\ge 1$. It makes no asymptotic assumption on $n$ or $D$. The formalisation covers the unweighted linear case. The separate high-probability estimate and weighted extension are outside its scope.

The algorithm starts with a finite vertex set and a finite family of edges. At each step it chooses an available edge uniformly, removes its vertices and discards every edge meeting it. The exact first-step average defines the expected leave. This is the algorithm in the introduction of the paper.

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
