# At most eight prime factors in the upper half

**AlAntonov · Research note for Kourovka Notebook 20.51**

For a prime $t$, call a prime $p$ a witness if $t/2<p<t$ and $\Omega(1+p(t-p))\le 8$. Here $\Omega$ counts prime factors with multiplicity. If $B(Y)$ counts the primes $t\le Y$ with no witness, then

$$
\lim_{Y\to\infty}\frac{B(Y)}{\pi(Y)}=0.
$$

The unconditional Lean theorem is `Kourovka2051.almost_all_prime_eight`. Its proof constructs witnesses in the narrower interval $t/2<p\le3t/4$. It establishes an arithmetic result connected to the group-construction strategy for problem 20.51. The original group existence problem remains a separate question. [Final proof](UpperHalfAlmostAll.lean) · [Definitions of the exceptions and the limit](UpperHalfDensity.lean)

## Proof

Write $X=16^k$, $Q_t(p)=1+p(t-p)$, $z=2^{46(\lfloor k/50\rfloor+1)}$, and $D=2^{97(\lfloor k/50\rfloor+1)}$. Sieve primes $t/2<p\le3t/4$ by the small prime factors of $Q_t(p)$. Every prime divisor $r$ of a surviving value satisfies $r\ge z\ge X^{23/100}$. Nine such factors would give a value greater than $X^2$, whereas $Q_t(p)<X^2$ in the range used. This argument includes repeated factors. [Sieve and witnesses](UpperHalfWitness.lean)

For $k\ge128$, a second-moment estimate produces one exceptional set $E_k$ with $|E_k|k^8\le192\pi(X)$. Outside it the local products of the quadratic satisfy the dimension-one bound on all real intervals, with parameter $O(1+\log k)$. The ratio of sieve exponents is exactly $97/46>2$. At that ratio the continuous lower sieve factor is positive, and Suzuki's explicit error tends to zero uniformly even with the growing dimension parameter. Consequently, for some $c>0$ the normalized Rosser main sum is at least $c/k^2$. [Local products](UpperHalfLocal.lean) · [Uniform main-term bound](UpperHalfMain.lean)

For $t\ge8$ and $X\le t k^3$, the logarithmic-integral mass of the prime interval is at least $X/(8k^4\log16)$. The maximal Bombieri–Vinogradov theorem applies at level $D$ to both moving endpoints. Cauchy's inequality and a second-moment bound for the quadratic root multiplicities give a total weighted error whose square is at most $C X^2/k^{23}$, uniformly in $t$. Thus the main term of order at least $X/k^6$ strictly exceeds the error for large $k$. Counting $E_k$, the small targets, and the block endpoint gives $B(16^k)k^3\le204\cdot16^k$ for all sufficiently large $k$. Monotonicity and Chebyshev's lower bound give the limit through every integer $Y$. [Progressions and mass](UpperHalfAP.lean) · [Weighted error](UpperHalfError.lean) · [Final comparison](UpperHalfAlmostAll.lean)

## Reproduce the kernel check

The check uses Lean 4.33.1. The versioned inputs are formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, goldbach-lean at `9d4c3a4010d42aedd9e7231bf94386019cfffccc`, and LeanArchitect at `78dd66840d3efe8c824c699fc03381cec817c271`. The external sources supply the maximal Bombieri–Vinogradov theorem, Mertens' bound, and the uniform lower linear sieve. The local files supply their application to $Q_t$ and the relative-density argument. [goldbach-lean](https://github.com/subfish-zhou/goldbach-lean/tree/9d4c3a4010d42aedd9e7231bf94386019cfffccc) · [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

On Linux with elan and Python 3 installed, set `PROOF_DIR` to the absolute directory containing this note. Use a new working directory for the following commands. The build directory may be reused with the same pinned sources.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git fc
git -C fc checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git clone https://github.com/subfish-zhou/goldbach-lean.git goldbach
git -C goldbach checkout --detach 9d4c3a4010d42aedd9e7231bf94386019cfffccc
git clone https://github.com/hanwenzhu/LeanArchitect.git architect
git -C architect checkout --detach 78dd66840d3efe8c824c699fc03381cec817c271
cd fc
lake exe cache get
lake env python3 "$PROOF_DIR/check_upper_half.py" ../goldbach ../architect ../upper-half-build
```

The checker compiles the transitive external Lean imports and all thirteen project modules. In one imported proof, mathlib 4.33.1 requires strict positivity of $1$ where the earlier release accepted a non-strict bound. The checker creates a build-local copy of that file and proves the required inequality with `norm_num`. The checked theorem statements are unchanged. The final declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`. [Check script](check_upper_half.py) · [Source hashes and kernel audit](UpperHalfAnalytic.check.json)
