# Statement and proof comparison

The source is Theorem 1.2, labelled `thm:mean`, on page 2 of *On the number of uncovered vertices of a random greedy matching* by Dong Yeap Kang and Abhishek Methuku. The preceding conjecture is numbered 1.1. The [Challenge](Challenge.lean) contains all mathematical definitions used by the statement.

| Manuscript | Lean |
| --- | --- |
| A finite vertex set of size $n$ | `S : Finset α` with $n=\#S$. Taking $S$ to be all of `Fin n` recovers labelled hypergraphs. |
| A $k$-uniform hypergraph | `H : Family α` and `UniformOn k S H`. Every edge is a subset of $S$ of cardinality $k$. |
| Linearity | `Linear H` requires that distinct edges intersect in at most one vertex. In this range a repeated edge would violate linearity. |
| $D$-regularity | For each $i$ in $S$, the cardinality of the family of incident edges equals the same integer $D\ge 1$. |
| Expected number of uncovered vertices | `expectedLeave S H` retains isolated vertices throughout and averages over the next available edge. |
| $K_k$ | The existential quantifier precedes the vertex type, the sets and $D$. The exponent uses real division and real powers. |

## The random variable

For a remaining family $H$ and vertices $S$, write $H_g$ for the edges disjoint from $g$. The function $L$ for the expected leave satisfies

$$
L(S,\varnothing)=|S|,\qquad
L(S,H)=\frac{1}{|H|}\sum_{g\in H}L(S\setminus g,H_g)\quad(H\ne\varnothing).
$$

In [Game](Greedy/Game.lean), `leave_stop`, `enough` and `expectedLeave_step` establish these identities and independence of the recursion limit once it is at least $|S|$. Every selection strictly reduces the vertex set. This also handles the empty initial set. The average is exact, with no simulation or truncation error.

This uses the paper's first definition of the algorithm. To see its agreement with the random-order description, condition on the first edge of a uniform ordering. It is uniform in $H$. The order induced on the edges disjoint from it is again uniform, and the other edges can never be accepted. The proof in Lean starts directly from the first definition. It does not separately construct the permutation model.

## Proof adaptations

1. **Comparison.** Write $q=k-1$, shift time to the interval $[-\log D/q,0]$ and give each available edge rate $r=\exp(qt)$. Then $d=1/r$. For a fixed state and an auxiliary trajectory, let $F$ denote an upper barrier and $L$ the exact expectation. Once the smaller vertex sets have been handled, the drift condition implies $(F-L)'\le |H|r(F-L)$. Multiplication by $\exp(-|H|r/q)$ gives a nonincreasing function. Its terminal value is nonnegative. This proves the comparison by finite induction. The argument avoids a construction of Poisson processes.
2. **Uniformity at least four.** A separate quadratic inequality yields a surplus in the energy estimate. The reference weight for the sum of squared relative deviations is $\exp((1/8-q)t)$. The remaining growth coefficient is bounded by a constant times $\exp(t/8)$, whose integral is at most eight.
3. **Triples.** The proof follows the manuscript's separation of noise and continuous deviations. It uses $f(x)=x^2+4x^2/(1+|x|)$, changing the coefficient from $5/2$ to $4$. The certificate in `Greedy/Convex.lean` proves a polynomial identity by ring operations and checks nonnegativity term by term. Twelfth moments control the error terms.
4. **Walks.** With $N_{ij}$ the indicator that distinct vertices $i,j$ are neighbours, put $P_{ij}=r\sum_v N_{iv}N_{jv}$. Then $r\sum_{i,j}P_{ij}^2$ represents the scaled fourth trace moment. Grouping the walks by endpoints gives a direct estimate including repeated edges and coincident endpoints.
5. **Conclusion.** The combined potential dominates the number of surviving vertices at the terminal time. Its initial value is at most a constant times $nD^{-1/q}$. The proof establishes existence of a constant and does not optimise its numerical value.

Theorem 1.3, Theorem 1.4 and Corollary 1.5 are outside this formalisation. The source manuscript is identified by the digest in [formalization.yaml](formalization.yaml).
