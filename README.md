# The weighted Sidorenko residual count at 5

This package proves a bound on OpenAI's `NonDirectPairProfile` in Lean 4.34.1. It addresses the [request for a cardinality estimate](https://github.com/bigospeedrun/verifier/issues/442#issuecomment-8123732825) on the 28 allowed pairs of the [Sidorenko residual race](https://bigospeedrun.com/other/sidorenko). It improves our earlier [26](https://github.com/phyous/sidorenko-residual-26-lean/tree/a2dd8fc2ef5a26b6f47f947a98707753a8d28c29) and [8](https://github.com/phyous/sidorenko-residual-26-lean/tree/0dec8c32e9bd968a9abd656136d9015c56ec9c9c) under the same support conditions.

## Statement

Let $K$ have odd order $q$ and $E$ be a symplectic space of dimension $2D$ over $K$. Write $\mathcal L$ for the Lagrangians. On the 33 distinguished pairs let $h$ have entries zero or two, supported on the 28 pairs with separation count one. For every $D\ge5$,

$$
|\mathrm{NonDirectPairProfile}(\omega,h)|\,
q^{(2/3)\sum_e\binom{h_e+1}{2}}
\le 2^{28}65^{56}\big((D+1)2^D\big)^{13}
|\mathcal L|^{13}q^{-D+5}.
$$

The gain exponent is $2m$ where $m$ is the size of the support. Each profile imposes the specified pair dimensions exactly, including the zeros. Nondirectness means the intersection spaces fail to form a direct sum. The support condition follows from zero separation excess. All definitions on the left side are from [OpenAI's Lean source](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sidorenko/Spans.lean).

This is one residual estimate. It establishes neither a dimension for the full Sidorenko construction nor the bound for arbitrary supports on all 33 pairs. The formal result is an upper bound. The following table names declarations in `SidorenkoSpansBridge`, all in [Result](Bridge/Result.lean).

| Declaration | Content |
| --- | --- |
| `weighted_zero_excess` | Displayed theorem for zero separation excess, with constants expanded |
| `weighted_bound_5` | Same theorem with the support hypothesis explicit |
| `nondirectPairProfile_card_bound_5_with_gain` | Exponent $-D+5-2m$ before the gain, $D\ge5$ |
| `nondirectPairProfile_card_bound_5` | Exponent $-D+5$ before the gain, every natural $D$ |

## Build and inspect

Lean and Mathlib are pinned in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). With elan installed, from the package root run

```sh
lake update
lake exe cache get
lake build Audit
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the types of the main results and axiom lists. The intended axioms are drawn from `propext`, `Classical.choice` and `Quot.sound`. Local checking uses direct Lean invocations on the modules in dependency order with the pinned Mathlib build and automatic implicit arguments disabled. No verification by the competition is implied.

## Proof overview

### Sparse support, $D\ge m+6$

Order just the active pairs by decreasing sum of the two degrees in that active graph. Place two consecutive ordered basis vectors on each active pair. Before a vector on $uv$, write $w$ for global rank so far, $r_u,r_v$ for the incident ranks and $\pi$ for the dimension of the intersection of the incident spans.

A global vector raises the global rank. A nonglobal one is quiet, single or double according as it raises zero, one or two incident ranks. Including the powers for containment in Lagrangians, their respective net upper exponents are $\pi,\pi,r_u+r_v-D,w+r_u+r_v-2D$.

Pay $\pi$ at **every** step. On a single or double subtract it first, so the incident term is $r_u+r_v-\pi$. This is bounded by $B$, the number of earlier slots touching at least one endpoint. In particular an earlier slot on this same pair counts just once. This discount is useful at the second slot.

Charge $\pi$ to earlier slots. Each earlier global contributes one on this same pair, each single contributes one if its growing endpoint is shared, and each double contributes the number of shared endpoints. Indeed, earlier incident rank increments count twice when both endpoints are shared, but a global touching either endpoint also raises the rank of the union span. Subtract those increases. Global-to-own charges total at most $m$.

For a single growing at $u$, let $x$ be the active degree of $u$ and $y$ the number of neighbors of $v$ through the current pair inclusive. Then $B$ plus the outgoing charges is at most $2x+2y-3$. All $y$ neighbors have degree at least $x$ by the ordering. Thus $2m\ge xy+y$, $m\ge x$, and $m\ge2x-1$ if $y\ge2$ by taking the union of two stars. Since $1\le x,y\le6$, these bounds give $2x+2y-3\le m+5$. Including the rank cost, the single saves $z=D-m-5$.

For a double let $i$ and $t$ count earlier and later pairs respectively and put $s=\deg u+\deg v$. The earlier slot count plus $B$ plus outgoing charges is at most $2i+2s-2$ on either slot. Deleting the last $t$ pairs leaves every earlier and current pair with degree sum at least $s-t$, since a single deletion costs at most one per surviving pair. Every nonempty subgraph has a pair of degree sum at most seven by a separate checked deletion order. Hence $2i+2s-2\le2m+10$, saving $2z$ after the rank cost.

[Schedule](Sidorenko/Schedule.lean) and [Order](Sidorenko/Order.lean) prove these order inequalities for every support. [Charges](Sidorenko/Charges.lean), [Bank](Sidorenko/Bank.lean) and [Transfer](Sidorenko/Transfer.lean) sum the bills. Nondirectness forces at least one single or double, so total net exponent is at most $m-z=2m-D+5$.

[Setup](Bridge/Setup.lean) counts ordered bases, [Plans](Bridge/Plans.lean) bounds choices along a trace, [Exponents](Bridge/Exponents.lean) proves the exponent identity and positivity of the defect, and [SpansBridge](Bridge/SpansBridge.lean) injects families with ordered bases into trace fibers. Each family contributes at least $q^{4m}/2^m$ basis choices and there are at most $65^{2m}$ traces. After dividing out the bases and returning $2m$ powers for the gain, the exponent is $-D+5$.

### Dense support, $5\le D\le m+5$

Count even the direct families. For a surviving vertex set with $a$ active edges seek a saving of $b(a)=2a+\min(a,D-5)$ powers relative to arbitrary labels. Keep overlap at most two on the 28 host pairs still present, and exactly two on the active pairs.

If any active degree is one, delete that leaf. Its single incident constraint saves three powers. Otherwise any deletion of $d$ active edges at a single vertex leaves at least $d/2$ other edges. Indeed each affected neighbor remains on an edge, so one remaining edge covers at most two of them. This is [Leaves](Bridge/Leaves.lean).

For $D\le9$ put $r=4$, otherwise $r=5$. If any two distinct sites have overlap at least $j=r+1$, choose such an ordered pair and delete one of them. Given the remaining labels this event costs at most
$$
2^j\big((D+1)2^D\big)q^{-j(j+1)/2}
$$
by counting $j$-spaces in the other endpoint and applying containment, as shown in [Rare](Bridge/Rare.lean). Deletion loses at most six active edges. The 15 or 21 powers saved cover $b(a)-b(a-d)$ using $a-d\ge d/2$.

Otherwise delete the first surviving vertex in the checked order in [Peel](Bridge/Peel.lean). The list of its active neighbors has size $d\le3$ and can end with two adjacent sites when $d=3$. For the deleted label $P$, count ordered vectors from $P\cap M$ for the specified neighbor labels $M$. Each vector slot has exactly $q^2$ choices given a valid $P$. Repetition and linearly dependent choices are allowed in this moment.

Suppose vectors already exposed span $U$, of dimension $s$, and $T$ is the list of remaining neighbor labels with repetitions. Use the potential exponent
$$
-Ds+\binom{s}{2}+\sum_{M\in T}\dim(U\cap M).
$$
At the empty list this is the containment estimate. For the next vector in $L$, put $a_0=\dim(U\cap L)$. Dependent choices cost $q^{a_0}$, canceled by removing this term. Ordinary fresh choices lie in $L\cap U^\perp$, of dimension $D-s+a_0$, canceled by the containment difference and removal of the term. Allow one power per two-slot block for the remaining slot of this same block.

If a fresh vector increases overlap with a different future block $M$, it lies in $L\cap(U+M)$ of dimension at most $s+\dim(L\cap M)$. With $h$ slots outside the block remaining, the extra exponent is at most
$$
2s+h+\dim(L\cap M)-D-a_0.
$$
On a second vector, either the first was fresh and $a_0\ge1$, or the rank is already smaller. [Pairs](Bridge/Pairs.lean) checks choices of blocks giving the following savings.

| $d$ | $D=5$ | $D=6$ | $D=7$ | $D=8$ | $D\ge9$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 3 | 3 | 3 | 3 | 3 |
| 2 | 4 | 5 | 6 | 6 | 6 |
| 3 | 6 | 6 | 6 | 7 | 9 |

At $D=5,d=2$ take one vector at the first neighbor and two at the second. The initial exception costs at most one extra power even for a four-dimensional overlap. The three slots supply six powers, of which one pays that exception and one the repetition. For $D\le7,d=3$ drop the first neighbor and take two vectors at each of the two adjacent ones. Their overlap is at most two, giving the saving six. All other cases use two vectors per neighbor.

[Star](Bridge/Star.lean) bounds the conditional prefactor by $6^6(D+1)2^D$. [Event](Bridge/Event.lean) checks the table covers $b(a)-b(a-d)$ using $a-d\ge d/2$ in the absence of leaves. [GraphBound](Bridge/GraphBound.lean) combines ordinary deletions and at most 169 ordered large-overlap events at each step. [Summation](Bridge/Summation.lean) absorbs $(170\cdot6^6)^{13}$ into $2^{28}65^{56}$. At the full set $b(m)=2m+D-5$, as needed before the gain.

## Sources and credits

* [OpenAI's original preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf) and [Lean sources](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sidorenko). The 16 included OAI files are unchanged.
* [Rohan Arun](https://github.com/rohanarun/sidorenko-template-refinements/tree/5ca68cb81cfcd7f1b32102b93e186b2b51d5e2f8) introduced the sequential type count. [Floration](https://github.com/floration/bigOspeedrunning/tree/981438ee549e4568d16d54d74dbd93ab057b8207/sidorenko) developed the reverse charge argument.
* [Max Petersen](https://github.com/mvp593/math/tree/3f309eba52c836952c365f53dd500d0b35ece628/sidorenko) formalized the sequential estimate at 28 and offset refinements. Reverse is unchanged. Graph, Rank and Sequence are adapted to a support-dependent order. Order and Charges extend the previous slot accounting.
* [Priyam Awasthi](https://github.com/priyam-awasthi/sidorenko-spans-bridge/tree/c326ddc2c43c13a4cdb2691b86031a6d9533a29a) supplied the bridge design and much of the basis, trace, containment and counting code. That snapshot's README explicitly left the build unchecked. This package adapts and repairs the Lean proofs, including the family injection and rank calculations, and replaces the residual accounting.
* New work with OpenAI Codex includes the active degree order, the union-span discount, the sparse charges and their proofs, conditional moments for short lists of neighbors, a leaf and large-overlap recursion, and the formal transfer through both regimes to the weighted count.

Distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for original notices.
