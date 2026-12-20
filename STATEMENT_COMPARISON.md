# Statement and proof comparison

The source is the revised manuscript *On the number of uncovered vertices of a random greedy matching* by Dong Yeap Kang and Abhishek Methuku. The source used for this comparison is a privately supplied manuscript. Its SHA-256 digest appears in [formalization.yaml](formalization.yaml). The preceding conjecture is 1.1. The labels and pages below refer to this version.

| Paper | Label | Page | [Lean declaration](Solution.lean) |
| --- | --- | --- | --- |
| Theorem 1.4 | `thm:weighted` | 3 | `Greedy.weighted` |
| Theorem 1.2 | `thm:mean` | 2 | `Greedy.mean` |
| Theorem 1.3 | `thm:tail` | 2 | `Greedy.probability` |
| Corollary 1.5 | `cor:codegree` | 3 | `Greedy.codegree` |

## Quantifiers and constants

For each integer $k\ge3$, `Greedy.weighted` produces two positive real constants $K,C$ and a proof of `Weighted k K C`. It takes no theorem as a hypothesis. The constants precede the quantifiers over the vertex type, weights, sets and degree. The other three declarations take `Weighted k K C` explicitly. This makes each implication a separate check and preserves both constants.

The [Challenge](Challenge.lean) defines a finite hypergraph by a vertex set `S : Finset α` with $n=\#S$ and a finite set `H` of distinct edge supports. `UniformOn` requires each support to be a $k$-element subset of $S$. One may take $S$ to be all of `Fin n`. Weights are positive reals. Their extension to sets outside $H$ is immaterial and can be chosen to be one. The same applies to pair bounds outside $S$, since those codegrees are zero.

Theorem 1.4 assumes every vertex has weighted degree $D\ge1$ and every pair of distinct vertices has weighted codegree at most one. Write $U$ for the size of the uncovered set and $T=K nD^{-1/(k-1)}$. The two conclusions are $\mathbb E U\le T$ and, for real $D>e$, $\mathbb P(U>T)\le C/\log\log D$. The latter gives the paper's big-O estimate on the full indicated range. The event uses strict inequality, and `Real.log` is the natural logarithm.

For Theorems 1.2 and 1.3, distinct supports intersect in at most one vertex. Giving every edge weight one therefore meets the weighted pair bound. The expectation holds for integral $D\ge1$. For the tail, integral $D\ge3$ implies $D>e$.

For Corollary 1.5, `m e` gives the positive multiplicity on each support, and `MaxCodegree` requires both an upper bound and an attaining pair. The attaining pair shows $D_0\ge\Lambda>0$. The weights $m(e)/\Lambda$ yield $D=D_0/\Lambda\ge1$ and pair weights at most one. Choosing uniformly among individual copies gives each support probability $m(e)/\sum_f m(f)$. All choices from a single support give the same next state. The theorem `payoff_scale` in [Statements](Greedy/Statements.lean) proves that dividing all weights by $\Lambda$ preserves the complete terminal payoff recursion. The same proof applies to the identity and to the indicator of the tail event.

## The algorithm

For any payoff $p$ on the leave size, write $L_p(S,H)$ for its expectation. Put $H_g=\{f\in H:f\cap g=\varnothing\}$ and $w(H)=\sum_{g\in H}\lambda_g$. The defining recursion is

$$
L_p(S,\varnothing)=p(|S|),\qquad
L_p(S,H)=\frac{\sum_{g\in H}\lambda_g L_p(S\setminus g,H_g)}{w(H)}
\quad(H\ne\varnothing).
$$

The denominator is positive for a nonempty family. Each step removes at least one vertex and retains every vertex outside the selected edge, including isolated ones. In [Game](Greedy/Game.lean), `leave_stop`, `enough` and `payoff_step` justify the recurrence and the sufficiency of $|S|$ steps. The empty vertex set has leave size zero. No truncation or simulation enters either estimate.

In the unweighted case, the first edge of a uniform ordering is uniform in $H$. Given that edge, the induced ordering on $H_g$ is uniform, and the discarded edges could never be accepted. This explains agreement with the permutation description in the paper abstract. Lean uses the stepwise algorithm directly. The permutation equivalence is an informal observation.

## Adaptations of the proof

The [earlier formalisation](https://github.com/methuku-git-hub/random-greedy-matching-lean/tree/7087c0bc0311947d705633358dd758bb32757fd9) proved the linear expectation theorem directly. The present development generalises its recursion, incidence estimates and potentials to weighted sums and adds upper tails. The previous name `Greedy.mean` now denotes the explicit deduction from the weighted statement.

1. **Backward comparison.** Let $q=k-1$, $s=-\log D/q$ and $r=\exp(qt)$ for $s\le t\le0$. Give each available edge the rate $r\lambda_e$. On a fixed state, after treating smaller vertex sets by induction, the drift inequality for a barrier $F$ implies $(F-L_p)'\le w(H)r(F-L_p)$. Multiplication by $\exp(-w(H)r/q)$ and the terminal inequality give the comparison. This avoids constructing continuous-time random clocks.
2. **Uniformity at least four.** A strict quadratic edge estimate controls the expectation. A higher moment bounds the jumps of the potential while the probability estimate is nontrivial. The finite comparison for a squared positive part gives the tail estimate.
3. **Triples.** The proof separates the jumps from the continuous part of the degree deviation. It uses $f(x)=x^2+4x^2/(1+|x|)$ and a polynomial identity checked in [Convex](Greedy/Convex.lean). A twelfth moment bounds the error terms. For distinct vertices $i,j$, let $N_{ij}$ be their weighted codegree and put $N_{ii}=0$. The quantity $r\sum_{i,j}(r\sum_v N_{iv}N_{jv})^2$ counts weighted pairs of two-step walks and controls a contribution to the variance.
4. **Probability for triples.** On the initial interval a finite polynomial in the scaled codegree matrix estimates the time integral of the continuous energy. The estimates telescope over consecutive powers of the polynomial step. In the middle interval a fourth-moment bound controls squared jumps. In the final interval a moment of order 32 bounds the large jumps. Taking the initial interval length proportional to $\log\log D$ gives the stated rate for large $D$. The elementary bound by one handles smaller $D>e$ with a larger fixed constant.

The comparison covers the four results listed above. It makes no separate claim about sharpness examples, the stronger rate discussed for larger uniformities, or other applications in the manuscript. The numerical constants in this proof are large. No claim of priority is made. [README](README.md) and [formalization.yaml](formalization.yaml) give authorship, automation, review and licence information.
