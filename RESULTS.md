# Guide to the formal results

Every entry below is in the namespace `Kirchhoff.Registration`. The declaration name links to its exact [specification](Challenge.lean). The proof and the application link to separate Lean files. The application imports [Solution](Solution.lean) and instantiates the statement with all its hypotheses. The [comparison list](comparator.json) contains precisely these 26 theorems. The 64 definitions and abbreviations have their values in both developments.

## Conventions

Write $\lambda$ for the spectral frequency of $\sqrt A$ and $\mu_z$ for the scalar spectral measure of $z$. The equation is
$$
u'' + 2\gamma(\sqrt A)u' + m(\|\sqrt A u\|^2)Au = 0.
$$
A law is admissible if it is locally Lipschitz on the nonnegative half-line and bounded below there by a positive constant. For the string and the singular examples we take $m(s)=1+s$. We use
$$
I=\int_1^\infty \frac{(1+\gamma(\lambda))(\varphi(\lambda)+\gamma(\lambda))}{\lambda^2}\,d\lambda.
$$
Both functions are nonnegative and nondecreasing, $\gamma$ on $[0,\infty)$ and $\varphi$ on $[1,\infty)$. Admissible damping also requires $\lambda^\theta/(1+\gamma(\lambda))$ to be nondecreasing on $[1,\infty)$ for some $\theta<1$. The Stieltjes theorem has different hypotheses. The endpoint $\sigma=1/2$ for power damping uses that theorem.

The **single-radius condition** is finiteness, at some $r>0$, of
$$
\int_{[1,\infty)} e^{r\varphi(\lambda)}\bigl(\lambda^3\,d\mu_{u_0}+\lambda\,d\mu_{u_1}\bigr).
$$
It implies the graph regularity $D(A^{3/4})\times D(A^{1/4})$. The **all-moments condition** uses $\lambda^q e^{\Theta\varphi(\lambda)}$ on both measures for every $\Theta,q>0$. In the real Dirichlet string these measures have atoms at $n\ge 1$ with masses given by squared Fourier coefficients in the basis $\sqrt{2/\pi}\sin(nx)$. The Lean function `frequency` uses zero-based indexing. `StringModes` adds a zero slot with zero data and puts physical frequencies at their positive indices.

In each blow-up result **one** solution on $[0,T)$ with $0<T<\infty$ has, for every real $b>0$,
$$
\lim_{t\uparrow T}\bigl(\|A^{1/2+b}u(t)\|^2+\|A^bu'(t)\|^2\bigr)=+\infty.
$$
The energy pair has no strong trace. This is distinct from the loss of higher regularity. We rule out extension in the indicated solution class. The conclusions leave open continuation in weaker classes.

## Spectral solutions and the positive direction

### [`globalThreshold`](Challenge.lean#L166)

For any nonnegative self-adjoint operator on a real or complex Hilbert space and any admissible Kirchhoff law, divergence gives a unique global spectral evolution. One positive data radius suffices.

[thm:dich](paper/s1.tex#L65) · [Proof](Unified/Record.lean#L256) · [Application](checks/Registration.lean#L20) · [Related tests](checks/DampingGlobal.lean)

### [`spectralModels`](Challenge.lean#L178)

Every such operator admits a multiplication model. The two weighted moments can be checked in any one model, including for continuous spectrum.

[thm:dich](paper/s1.tex#L65) · [Proof](Unified/Record.lean#L285) · [Application](checks/Registration.lean#L37) · [Related tests](checks/Representation.lean)

### [`globalStieltjes`](Challenge.lean#L204)

For nonnegative Borel damping of at most linear growth, the Stieltjes test gives global solvability. It uses a minorant of the damping and a data weight, both continuous, nonnegative and nondecreasing on $[1,\infty)$. With spectrum in $[1,\infty)$ and a uniformly positive minorant, the bound on modal energy contains $\exp(-\kappa\gamma(\lambda)t)$. The constant $\kappa>0$ depends only on the positive lower bound for the law and the growth bound G for the damping. The prefactor may depend on the solution.

The data enter this theorem with $r=1$. Write $\rho$ for the minorant and put $W=\varphi+\rho$. The condition on the two functions is
$$
\int_{(1,\infty)}\frac{dW(\lambda)}{n(\lambda)}=\infty,\qquad
n(\lambda)=\max_{1\le y\le\lambda}\frac{y}{1+\rho(y)}.
$$
In particular $\rho$ need only bound the damping from below at high frequencies. The decay estimate requires the gap and positivity hypotheses above.

[thm:global](paper/dg.tex#L41) · [Proof](Unified/Record.lean#L327) · [Application](checks/Registration.lean#L65) · [Related tests](checks/Stieltjes.lean)

## The real string and zero damping

### [`shortStringBlowup`](Challenge.lean#L309)

Finiteness yields a real smooth Dirichlet field and its exact sine evolution. Its lifetime and loss of doubled energy can both be smaller than prescribed positive bounds. The data meet every moment bound. No graph-continuous spectral solution with these data reaches the terminal time.

[thm:dich](paper/s1.tex#L65) · [Proof](Unified/Record.lean#L535) · [Application](checks/Registration.lean#L99) · [Related tests](checks/Blowup.lean)

### [`criterionZero`](Challenge.lean#L337)

At zero damping the criterion is exactly the extended integral of the weight divided by squared frequency.

[eq:dini](paper/s1.tex#L57) · [Proof](Unified/Record.lean#L601) · [Application](checks/Registration.lean#L103) · [Related tests](checks/Criterion.lean)

### [`undampedStringBlowup`](Challenge.lean#L341)

Finiteness of the undamped integral is equivalent to existence of one energy-conserving classical string solution with all the weighted moments, full blow-up and no strong energy trace.

[thm:main](paper/s1.tex#L109) · [Proof](Unified/Record.lean#L606) · [Application](checks/Registration.lean#L109) · [Related tests](checks/Blowup.lean)

### [`globalStringThreshold`](Challenge.lean#L381)

The undamped integral diverges exactly when every physical pair satisfying the single-radius condition with powers three and one gives a global solution. The solution pair is continuous in $D(A^{3/4})\times D(A^{1/4})$ and the equation holds in the dual of $D(A^{1/4})$.

[thm:main](paper/s1.tex#L109) · [Proof](Unified/Record.lean#L656) · [Application](checks/Registration.lean#L121) · [Related tests](checks/Global.lean)

## Denjoy–Carleman classes

We normalize the positive log-convex sequence by $M_0=1$ and assume $M_k^{1/k}\to\infty$. The extensions are smooth, odd and $2\pi$-periodic. Roumieu allows some $B>0$ in the derivative bound $CB^k M_k$. Beurling requires every $B>0$, with $C$ allowed to depend on $B$.

### [`carlemanCriteria`](Challenge.lean#L429)

Quasi-analyticity in the odd periodic class is equivalent to the full-line uniqueness test and to divergence of the sum of consecutive ratios $M_k/M_{k+1}$. For each $B>0$, an equivalent test is $\int_1^\infty \psi(\lambda/B)\lambda^{-2}\,d\lambda=\infty$, where $\psi(t)=\sup_k\log(t^k/M_k)$.

[cor:DC](paper/s1.tex#L291) · [Proof](Unified/Record.lean#L716) · [Application](checks/Registration.lean#L137) · [Related tests](checks/DenjoyCarleman.lean)

### [`roumieuGlobalThreshold`](Challenge.lean#L437)

Quasi-analyticity is equivalent to global solvability in the undamped graph spaces for every pair of Roumieu initial data.

[cor:DC](paper/s1.tex#L291) · [Proof](Unified/Record.lean#L726) · [Application](checks/Registration.lean#L142) · [Related tests](checks/DenjoyCarleman.lean)

### [`roumieuGlobalSmooth`](Challenge.lean#L441)

In the quasi-analytic case one undamped classical solution realizes the given pair on every finite strip. It conserves energy and belongs with its velocity to all real power domains.

[cor:DC](paper/s1.tex#L291) · [Proof](Unified/Record.lean#L730) · [Application](checks/Registration.lean#L150) · [Related tests](checks/DenjoyCarleman.lean)

### [`beurlingBlowup`](Challenge.lean#L448)

Quasi-analyticity fails exactly when some pair of Beurling initial data gives a singular solution with no global evolution in those graph spaces. One nondecreasing weight $\varphi$ with $\int_1^\infty\varphi(\lambda)\lambda^{-2}\,d\lambda<\infty$ dominates all positive integer dilations of the associated logarithm up to one additive constant per dilation.

[cor:DC](paper/s1.tex#L291) · [Proof](Unified/Record.lean#L738) · [Application](checks/Registration.lean#L159) · [Related tests](checks/DenjoyCarleman.lean)

## Damping, powers and critical orders

Here $\gamma(\lambda)=\delta\lambda^{2\sigma}$ in the power cases, with $\delta>0$ and $0\le\sigma\le 1/2$. For $\sigma<1/4$ the critical order is $s_c=1/(1-2\sigma)$.

### [`dampedStringThreshold`](Challenge.lean#L483)

For the damped string, divergence is equivalent to global modal solvability of every physical pair in the single-radius weighted class. This gives necessity for a universal data assertion.

[thm:dich](paper/s1.tex#L65) · [Proof](Unified/Record.lean#L813) · [Application](checks/Registration.lean#L171) · [Related tests](checks/Threshold.lean)

### [`boundedCarleman`](Challenge.lean#L488)

Bounded admissible damping preserves the dichotomy. In the quasi-analytic case every pair of Roumieu initial data gives a global smooth solution. Otherwise a Beurling counterexample can have arbitrarily short lifetime.

[cor:DC](paper/s1.tex#L291) · [Proof](Unified/Record.lean#L845) · [Application](checks/Registration.lean#L179) · [Related tests](checks/BoundedDC.lean)

### [`globalPowerDamping`](Challenge.lean#L497)

For damping 2δA^σ with $\delta>0$ and σ between zero and one half, graph data suffice from one quarter onward. Below one quarter, all positive Gevrey orders through the critical order give global solutions for general operators and admissible laws.

[cor:thr](paper/s1.tex#L190) · [cor:gevrey](paper/s1.tex#L211) · [Proof](Unified/Record.lean#L864) · [Application](checks/Registration.lean#L191) · [Related tests](checks/DampingPowers.lean)

### [`powerSmoothing`](Challenge.lean#L510)

Assume an admissible law, graph data and spectrum in $[1,\infty)$. Damping 2δA^σ with $\delta>0$ and σ from one quarter through one half puts both components in every real power domain at every positive time.

[cor:decay](paper/dg.tex#L415) · [Proof](Unified/Record.lean#L889) · [Application](checks/Registration.lean#L204) · [Related tests](checks/DampingUniform.lean)

### [`singularPowerDamping`](Challenge.lean#L524)

Below one quarter one real singular pair satisfies the Gevrey moment condition at a positive radius exactly for orders above the critical order. It works at every radius there, with arbitrarily small lifetime and loss budgets.

[cor:gevrey](paper/s1.tex#L211) · [Proof](Unified/Record.lean#L909) · [Application](checks/Registration.lean#L220) · [Related tests](checks/SharpPowers.lean)

### [`stringModesUnique`](Challenge.lean#L540)

For nonnegative damping on the frequency slots, two graph-continuous modal solutions with the same data agree on their common forward interval.

[thm:dich](paper/s1.tex#L65) · [Proof](Unified/Record.lean#L944) · [Application](checks/Registration.lean#L226) · [Related tests](checks/SharpPowers.lean)

### [`powerStringThreshold`](Challenge.lean#L547)

For positive damping the sharp threshold for spectrally smooth data on the string is one quarter. Both components must lie in every nonnegative power domain. Below one quarter the reduced integral tests every monotone weight and the largest order admitting global solvability for all Gevrey data is $1/(1-2\sigma)$.

[cor:thr](paper/s1.tex#L190) · [cor:gevrey](paper/s1.tex#L211) · [Proof](Unified/Record.lean#L956) · [Application](checks/Registration.lean#L237) · [Related tests](checks/SharpPowers.lean)

## The constant-friction problem

The equation is $\varepsilon u''+u'+(1+\|\sqrt A u\|^2)Au=0$. A strong solution lies in $C^2(H)\cap C^1(D(A^{1/2}))\cap C^0(D(A))$ on its time interval. We interpret [Ghisi and Gobbino, §7, Open problem 1](https://arxiv.org/abs/0912.3694v1) in the regularity class of their (4.3) and Theorem 5.1. The question itself specifies no separate solution class.

### [`string_laplacian`](Challenge.lean#L573)

The sine multiplier with eigenvalues n², n ≥ 1, gives a densely defined positive self-adjoint operator on the separable real string space with lower bound one.

[cor:open](paper/s1.tex#L237) · [Proof](Unified/Record.lean#L1004) · [Application](checks/Registration.lean#L250) · [Related tests](checks/SharpFriction.lean)

### [`constant_friction_counterexample`](Challenge.lean#L592)

For each positive mass there are data in every Gevrey order above one at all radii, a unique local strong solution with a smooth pointwise representative and no strong solution through the terminal time. The pair may depend on the mass.

[cor:open](paper/s1.tex#L237) · [Proof](Unified/Record.lean#L1030) · [Application](checks/Registration.lean#L279) · [Related tests](checks/SharpFriction.lean)

## General spectra, open sets and manifolds

Every sufficiently large real frequency lies within a fixed distance of the spectrum of $\sqrt A$. No eigenbasis is required. The two forms use the closure of the compactly supported gradient and the full weak gradient. They need not coincide on an incomplete manifold.

### [`operator_threshold`](Challenge.lean#L706)

Assume a real Hilbert space with relatively dense high frequencies. For each positive loss budget, finiteness is equivalent to existence of a smooth singular solution whose data have all weighted moments and whose loss of doubled energy is at most that budget. Taking half the requested budget gives strict inequality. Its initial spectral support lies in $[1,\infty)$. The same trajectory in the original space works in every spectral model.

[thm:ops](paper/s1.tex#L325) · [thm:opsd](paper/s1.tex#L325) · [Proof](Unified/Record.lean#L1288) · [Application](checks/Registration.lean#L293) · [Related tests](checks/Operators.lean)

### [`undamped_operator_threshold`](Challenge.lean#L712)

For these operators, zero damping gives the exact undamped criterion with conserved energy, including when there are no eigenvectors.

[thm:ops](paper/s1.tex#L325) · [Proof](Unified/Record.lean#L1299) · [Application](checks/Registration.lean#L299) · [Related tests](checks/Operators.lean)

### [`euclidean_threshold`](Challenge.lean#L769)

Every nonempty open subset of a positive-dimensional Euclidean space admits the two variational Laplacians. Both have relatively dense high frequencies and satisfy the damped and undamped thresholds.

[cor:domains](paper/s1.tex#L350) · [Proof](Unified/Record.lean#L1458) · [Application](checks/Registration.lean#L317) · [Related tests](checks/Domains.lean)

### [`euclidean_representatives`](Challenge.lean#L781)

For the trajectories just constructed the displacement, velocity, acceleration and damping term have smooth interior representatives satisfying the pointwise equation. On bounded smooth domains they are smooth up to the boundary and obey the corresponding homogeneous condition.

[cor:domains](paper/s1.tex#L350) · [Proof](Unified/Record.lean#L1478) · [Application](checks/Registration.lean#L345) · [Related tests](checks/Domains.lean)

### [`operator_power_domains`](Challenge.lean#L922)

For each such operator, $0\le\sigma<1/4$, $\delta\ge 0$ and positive loss budget, there is a singular pair of initial data in all the exponential domains, at every radius, for orders $s>1/(1-2\sigma)$ when $\delta>0$ and $s>1$ when $\delta=0$.

[cor:domains](paper/s1.tex#L350) · [cor:gevrey](paper/s1.tex#L211) · [Proof](Unified/Record.lean#L1803) · [Application](checks/Registration.lean#L363) · [Related tests](checks/Operators.lean)

### [`manifold_operators`](Challenge.lean#L949)

For a nonempty positive-dimensional smooth Riemannian manifold without boundary, both variational Laplacians have the spectral cover and both thresholds. The resulting solutions have smooth physical representatives in charts. Completeness of the metric is unnecessary.

[cor:domains](paper/s1.tex#L350) · [Proof](Unified/Record.lean#L1853) · [Application](checks/Registration.lean#L393) · [Related tests](checks/Manifolds.lean)

## Further checks

The shared construction has its own tests for the [certified chain](checks/Chain.lean), [waiting times](checks/FamilyWaiting.lean), [trial curves](checks/Trials.lean) and [energy at intermediate times](checks/EdgeFloor.lean). The threshold can depend on the fixed waiting family. Once this family is fixed, a single lower bound on the starting scale works for every subsequent stage. See [the construction statement](paper/s3.tex) and [its proof](Unified/WaitTheorem.lean).

The [extension step](paper/s7.tex#L294) in the article applies to a finite stage satisfying its listed tests. The [Lean induction](Unified/WaitHistory.lean#L63) starts at the empty stage and retains information about signs and the preceding transfers. It constructs the sequence needed for the [fixed-family theorem](Unified/TerminalFamilyWaiting.lean#L118). The 26 compared statements do not include a separate theorem extending every prefix given only the article's stage conditions.

The [sparse staircase](paper/s1.tex) has jumps $N_k/2^k$ at $N_k=2^{2^k}$ for $k\ge0$. Its undamped integral is exactly two. No constant multiple of a positive weight satisfying [the earlier phase condition (2.9)](https://hexagonmath.org/pdf/2612.08138v1#page=7) dominates it eventually, even on the integers. The [application](checks/SparseJumps.lean) verifies the integral, the comparison and a classical solution with a full left blow-up limit for this very weight.

The [logarithmic tests](checks/DampingLogWeights.lean), [undamped logarithmic classes](checks/LogSubclass.lean) and [eigenfrequency version](checks/Eigenfrequencies.lean) are supporting results in the proof library. The [verification procedure](VERIFICATION.md) covers these additional declarations separately from the 26 compared theorems.

## Reading the estimates

* In the [induction](paper/s7.tex#L563), take the maximum of the two Euclidean pair norms on a switch section, as in the [weighted inverse](paper/s6.tex#L79). Then (S1) bounds the entire error by $C_*r_s$. With the Euclidean norm on all four coordinates, $2C_*r_s$ suffices in that intermediate estimate. The summation still tends to zero, and the [final bound](paper/s7.tex#L1029) is componentwise.
* For the [logarithmic damping example](paper/powers.tex#L58) with $\varphi=0$, the power integral in the logarithmic variable tests convergence. The linear term $\gamma(\lambda)/\lambda^2$ is integrable for every fixed exponent $p$. The quadratic term gives the cutoff at $p=1/2$.
* In the [spectral construction](Damping/SpectralWindows.lean#L42), reducing each frequency window by the factor $1/(2(1+\gamma(1)))$ bounds both oscillations without changing the nonzero projection argument. The operator threshold uses the stated damping profile. The [additional observation](paper/s9.tex#L203) on selecting Borel sets for a prescribed waiting family is outside that statement.
