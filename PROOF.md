# A partition injection for OEIS A047968

Let $p(d)$ count the integer partitions of $d$, and put

$$
A(n)=\sum_{d\mid n}p(d)\qquad(n\ge 1).
$$

Franklin T. Adams-Watters conjectured on April 19, 2014 that $A$ is strictly increasing from index seven onward. The threshold matters since $A(6)=17$ and $A(7)=16$. [OEIS A047968](https://oeis.org/A047968)

**Theorem.** For every $n\ge7$, we have $A(n)\le p(n+1)<A(n+1)$. In particular, $A(m)<A(n)$ whenever $7\le m<n$.

## Proof

We inject the partitions counted by $A(n)$ into the partitions of $n+1$. The input is a partition of some positive divisor $d$ of $n$. Its weight determines $d$, so these input families are disjoint.

If $d=n$, append a part of size one. Removing a single one recovers the input. We will give every proper-divisor input an image with all parts at least two.

Suppose now that $d<n$. Write the input in decreasing order as $\lambda=(a,\lambda_2,\ldots,\lambda_\ell)$. Define its **marker** by

$$
M=n+1-d-\ell.
$$

Since $d$ is a proper divisor, $2d\le n$. Also $a+\ell-1\le d$, since each of the other $\ell-1$ parts contributes at least one. Thus
$$
M-a=(n-2d)+(d-a-\ell+1)\ge0.
$$

**When $M>a$**, raise each part of $\lambda$ by one and insert $M$ as the first part. The resulting list is decreasing, allowing equality, and has weight $d+\ell+M=n+1$. Every part is at least two. To recover the input, remove a largest part and subtract one from each remaining part. Ties between largest parts give the same partition. The recovered weight is $d$, a divisor of $n$.

**When $M=a$**, both terms in the preceding display vanish. Hence $n=2d$, and the input is a hook $(a,1^{d-a})$, where the exponent denotes repetition. Since $n\ge7$ is even here, $d\ge4$.

- If $a=1$, give the all-ones partition the singleton image $(n+1)$. Every other proper-divisor image has at least two parts.
- If $a\ge2$, give the hook the image $(a+1,a,2^{d-a})$. Its weight is $2d+1=n+1$. The recovery rule of the preceding paragraph would return weight $d-1$. This weight cannot divide $n=2d$, since then $d-1$ would divide $2d-2(d-1)=2$, although $d-1\ge3$. This distinguishes the hook images. Their largest part recovers $a$, and $n/2$ recovers $d$.

For example, at $n=10$ the partition $(2)$ of the divisor two maps to $(8,3)$. The hook $(3,1,1)$ of the divisor five maps to $(4,3,2,2)$. Trying the ordinary recovery rule on the latter gives $(2,1,1)$, of weight four. Four does not divide ten, so the decoder recognizes the hook.

The construction is injective. This proves $A(n)\le p(n+1)$. Both $1$ and $n+1$ divide $n+1$, and they are distinct, so $A(n+1)\ge p(n+1)+p(1)=p(n+1)+1$. Chaining the adjacent strict inequalities gives the claim for all pairs. ∎

## Research record, November 26, 2026

- The registry identified this problem as `oeis-a047968`, attributed it to Adams-Watters, and returned an empty Lean declaration and no recorded solution. OEIS revision 47, dated August 2, 2026, still described the exact assertion as a conjecture. [Registry record](https://lefttosolve.com/api/problems/oeis-a047968) · [OEIS revision record](https://github.com/oeis/oeisdata/blob/main/seq/A047/A047968.seq)
- Searches covered the sequence ID, author, monotonicity of the divisor sum of partition numbers, the inverse Möbius transform of the partition numbers, and the sum over proper divisors. The related proper-divisor sequence supplies identities and data. The searches found no prior proof of this monotonicity assertion. Absolute priority remains open to new bibliographic evidence. [Related sequence A168111](https://oeis.org/A168111) · [OEIS Open corpus](https://github.com/epoch-research/LeanOpenProblems) · [Prior OEIS proof collection](https://github.com/Eppie/oeis-proofs)
- Two tempting registry candidates had earlier public resolutions. The tree domination conjecture WOWII 372 had an existing Lean proof. The tripling sequence A331631 had a public proof of its permutation property. Both were dropped during screening. [WOWII 372 prior result](https://github.com/google-deepmind/formal-conjectures/pull/8305) · [A331631 prior result](https://github.com/google-deepmind/formal-conjectures/issues/7826)
- The critical proof step was identifying exactly when the marker fails to be largest after raising the original parts. The two nonnegative summands in $M-a$ isolate the hooks at the divisor $n/2$. The failed ordinary decoding then distinguishes those hooks by divisibility.
- The Lean development proves exhaustive enumeration with no duplicates, the range and injectivity of the encoding, the adjacent inequality, and strict increase on the full tail. Its final theorem quantifies over all natural indices in the stated range. The first twelve computed values also match the OEIS data. Build and audit commands appear in the README.

The registry-format proof uses Mathlib’s native integer partitions and divisor sets. On the pinned source revisions, the official local checker returned `accepted` for both files. Its proof verdict lists exactly `propext`, `Classical.choice`, and `Quot.sound`. The registry still requires an owner-authored submission and a human review of the new statement. [Checker outputs and hashes](verification.json)
