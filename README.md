# The Leading Satisfiability Threshold and Entropy of Random Quantum k-SAT

*Universality across general and product constraints.*

**Vlado Vojdanovski**

[Paper (PDF)](paper/random-quantum-k-sat.pdf) · [Theorem statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Project record](formalization.yaml)

A clause acts on $k$ of $n$ sites, each of local dimension $q$. It imposes $r$ linear tests on those sites. The entire common kernel is available for solutions, including entangled states. One model permits general tests. In the other, each test is a tensor product of one-site covectors.

## Main results

For fixed $q \ge 2$ and $r \ge 1$, let $\alpha_{\mathrm{s}}$ be the supremum of clause densities giving a nonzero kernel with high probability, and $\alpha_{\mathrm{u}}$ the infimum giving a zero kernel with high probability. A density $a$ means $\lceil an \rceil$ clauses. Take the limit in $n$ first. For both choices of tests and for supports sampled independently or uniformly without replacement,

$$
\lim_{k\to\infty} \frac{r k^2}{q^k}\alpha_{\mathrm{s}}(k)
= \lim_{k\to\infty} \frac{r k^2}{q^k}\alpha_{\mathrm{u}}(k)
= \frac{1}{e}.
$$

This determines the common leading term. The two endpoints may differ at a fixed arity.

At $\lceil u e^{-u} q^k n/(r k^2)\rceil$ clauses for $0 \le u \le 1$, the kernel dimension $D$ is positive with high probability for every sufficiently large arity, and

$$
\frac{k^2}{n}\log\frac{q^n}{D} \longrightarrow u - \frac{u^2}{2}
$$

in probability as $n$ and then $k$ tend to infinity. At $u=1$ this gives a deficit of $1/2$ at scaled load $1/e$. The two models use the same support draw. Logarithms are natural.

## Reading the formal statements

All ten statements in [Solution.lean](Solution.lean) are in `QuantumKSAT`. The [independent specification](Challenge.lean) defines the model using Mathlib alone. Its ten proof placeholders are intentional. Each corresponding Lean proof uses only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Mathematical content |
| --- | --- |
| `leading_threshold` | The two limits above, each with the literal value `1 / Real.exp 1`. |
| `entropy_profile` | Simultaneous positivity and the entropy formula in both models. |
| `critical_entropy` | The exact endpoint of the entropy law, with both constants explicit. |
| `varying_threshold` | Both density limits with varying local dimension and rank under the conditions below. |
| `all_rows` | At the lower load the same supports work for every choice of rows, including rows chosen after seeing the supports. |
| `varying_entropy` | The common entropy law for moving loads inside the lower region. |
| `vanishing` | Both generic kernels vanish at the upper load. |
| `generic_dimensions` | Almost sure attainment of both minimum dimensions for a joint coefficient law with absolutely continuous marginals on the local coordinates. |
| `qubit_bound` | The rank-one qubit integral bound in Appendix A for every $k \ge 3$. |
| `qubit_three` | The strict upper bound $1.687$ on the rank-one qubit unsatisfiable density at $k=3$. |

For varying parameters write $\Lambda=q^k/r$. A scaled load $x$ gives $\lceil x\Lambda n/k^2\rceil$ clauses. Assume $\Lambda/(k^2\log k)\to\infty$. The upper load is

$$
x_+ = 1/e + 8\cdot10^6 \left(\sqrt{\log(k)/k} + k\sqrt{\log(k)/\Lambda}\right).
$$

The lower and entropy conclusions additionally require $\Lambda \ge e q^2$. The lower load is

$$
x_- = (1-1/k)^{k-1} - 20 k\sqrt{\log(\Lambda)/\Lambda}.
$$

For $0\le x_k\le x_-$ eventually, with $x_k\to x\in[0,1/e]$, use the unique $u\in[0,1]$ satisfying $u e^{-u}=x$ in the entropy formula. The varying-parameter threshold limit requires the additional inequality eventually. For fixed $q,r$ all the needed inequalities, including $1/e\le x_-$, eventually hold.

The formalization takes the minimum kernel dimension in each parameter space. The [polynomial argument](QubitThreshold/QPencilModel.lean) exhibits a nonempty Zariski open set attaining the minimum. [Measure-theoretic lemmas](QubitThreshold/QPencilSampling.lean) relate the finite support probabilities to actual coefficient draws. The support probability on an empty sample space is defined as zero. For each sufficiently large fixed $k$ the number of available supports eventually exceeds every linear clause count. Positivity appears inside the entropy event, so the totalized real logarithm at zero plays no role.

## How the proof works

* [Incidence bounds](QubitThreshold/QIncidence.lean), [marking](QubitThreshold/QMark.lean) and [shortening](QubitThreshold/QShorten.lean) control the dimension loss for arbitrary rows. [QLimit](QubitThreshold/QLimit.lean) gives the satisfiable region and the upper bound on the entropy deficit.
* [Witnesses](QubitThreshold/QWitness.lean) put many coordinate tests in a limit of row spaces using one product specialization. The formal construction separates powers by row and excludes roots with small dense witnesses. [QWordProgress](QubitThreshold/QWordProgress.lean) estimates a weighted count of surviving words. This gives the other half of the entropy formula.
* [Several simultaneous tests](QubitThreshold/QWindow.lean) bound the conditional entropy of a surviving family. [Rank drift](QubitThreshold/QDrift.lean) then eliminates the remaining dimension. [QUnsat](QubitThreshold/QUnsat.lean) gives the explicit upper load.
* [QMain](QubitThreshold/QMain.lean) combines the probability bounds and the two sampling conventions. [QFiniteQubit](QubitThreshold/QFiniteQubit.lean) proves the appendix bound using binary coordinate projections in a pivot basis. [Three](QubitThreshold/Three.lean) certifies the numerical inequality by rational estimates.

## Building and checking

The toolchain and Mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). With Lean managed by Elan, run

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

The [Comparator configuration](comparator.json) selects all ten results. The [manual workflow](.github/workflows/palomar.yml) runs Palomar’s full mechanical preflight against the selected commit.

## Authorship and sources

Vlado Vojdanovski directed the investigation and supplied the mathematical manuscripts. OpenAI Codex agents assisted with the mathematical development, prepared the combined paper, wrote the Lean proofs and compared the statements with the paper. The [project record](formalization.yaml) describes the sources, scope and review. The project is released under [Apache 2.0](LICENSE).
