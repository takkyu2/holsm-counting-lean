# Lieb–Schultz–Mattis Constraints Beyond Ground States and Low-Temperature Thermodynamics of Two-Dimensional Bose Metals

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves three
families of nonperturbative spectral-multiplicity constraints and
low-temperature thermodynamic lower bounds for two-dimensional
translation-invariant, finite-range lattice models with finite-dimensional unit
cells, commuting integer on-site charges, and locally charge-conserving
interactions on compatible finite tori $q : \mathbb{Z}^2 \twoheadrightarrow G$
(including tilted periodic identifications):

1. **Rank-free Lieb–Schultz–Mattis momentum multiplicities** (unconditional; no
   optical hypothesis, no bound on rank or bandwidth below the cut, and no
   adiabatic flux-gap assumption), establishing exact momentum-shift invariance
   and Smith-normal-form divisibility across any vacant cut (and on any band
   separated by empty margins of width $g$ at both ends) together with level
   accumulation from any nonempty cut.
2. **Superpolynomial state counts in fixed open positive-energy shells** at
   every momentum inside a cone centered at the reference momentum for
   normalized states of definite charge and momentum (with vanishing spectral
   support width above the sector bottom) converging locally to a state with
   two-sided linear imaginary-frequency Peierls response (with no aspect-ratio
   bound on the growing tori).
3. **Single-sector extensive logarithmic state counts and low-temperature
   pressure and entropy lower bounds** derived solely from one
   translation-invariant energy-density minimizer on the infinite plane
   satisfying the linear imaginary-frequency optical bounds, **without
   requiring convergence or phase selection of finite-volume periodic ground
   states**, together with unconditional existence of a convex,
   shape-independent grand-canonical pressure $P(T)$ for which the minimum
   invariant energy density is attained and equals $-P(0)$.

Set the unit-cell area, charge unit, and $\hbar$ to one, use natural
logarithms, and equip $\mathbb{R}^2$ with the maximum norm
$\lVert (x, y) \rVert_\infty = \max(\lvert x \rvert, \lvert y \rvert)$.
For a finite abelian quotient $q : \mathbb{Z}^2 \twoheadrightarrow G$, write

$$
V = \lvert G \rvert,
\qquad
L = \sqrt{V},
\qquad
\ell(q) = \min_{0 \ne z \in \ker q} \lVert z \rVert_\infty.
$$

A **shape bound** $D > 0$ means $\ell(q) \ge L / D$ (`NoWrap`), and a sequence
`Spin.Growing X D` satisfies $L_i \to \infty$ with eventual shape bound $D$
(while `growing` requires only $\ell(q_i) \to \infty$). A microscopic model
(`Spin.Model`) specifies a finite nonempty on-site basis $\sigma$, a finite
cluster $S \subset \mathbb{Z}^2$ containing $0$, a Hermitian local interaction
$h$ on $\ell^2(\sigma^S)$ (incorporating any fixed chemical potential), and
finitely many commuting Hermitian on-site orbital charges $n_a$ at intracell
positions $\rho_a \in \mathbb{R}^2$ satisfying

$$
e^{2 \pi \mathrm{i} n_a} = 1,
\qquad
\biggl[h, \sum_{s \in S} \sum_a n_{s, a}\biggr] = 0.
$$

For any torus $X$ whose quotient $q$ is injective on $S$, translating $h$ and
$n_a$ onto $\ell^2(\sigma^G)$ defines $H = \sum_{x \in G} h_x$,
$Q = \sum_{x \in G, a} n_{x, a}$, ground energy $E_0 = \min \mathrm{spec}\thinspace H$,
and shifted Hamiltonian $K = H - E_0$. Translation operators $U_z$ act by
shifting observables from $x$ to $x + z$; a momentum character
$k \in \widehat{G}$ acts via $U_z \psi = k(z) \psi$, where character addition
denotes pointwise multiplication and $k(q(z)) = e^{\mathrm{i} u \cdot z}$ for
any reciprocal representative $u \in \mathbb{R}^2$. Every state count is a
**complex dimension of a spectral subspace** (including degeneracies).

## Main results

**1. Rank-free Lieb–Schultz–Mattis momentum counting and spacing.** Fix a
microscopic model $A$ and shape bound $D > 0$. There exist constants
$C, L_0 > 0$ such that for every torus $X$ with $\ell(q) \ge L / D$ and
$L \ge L_0$, every integer total charge $N \in \mathbb{Z}$, and every spectral
cut $b \in \mathbb{R}$, setting $g = C (\log L) / L$, if the compressed
Hamiltonian $H_N = H \rvert_{Q = N}$ has no eigenvalue in the open interval
$(b, b + g)$, then the cumulative dimension $d_b$ on $(-\infty, b]$ and its
momentum-resolved dimensions $m_b(k)$ satisfy (`Holsm.Spin.orbit`; abstract
sector version `Holsm.torus_orbit`):

$$
m_b(k) = m_b(k + N p) \quad (\forall k, p \in \widehat{G}),
\qquad
D_N := \lvert N \widehat{G} \rvert \ \text{divides}\ d_b,
$$

and whenever $\gcd(N, V) = 1$, $m_b(k) = m_b(l)$ for all $k, l \in \widehat{G}$.
The same orbit law holds on any isolated band $(a, b]$ whenever $(a, a + g)$ is
also empty. There is **no** upper bound on the rank $d_b$ or energy bandwidth
below the cut, and **no** assumption of a spectral gap along adiabatic flux
insertion. Every finite quotient $q : \mathbb{Z}^2 \twoheadrightarrow G$ admits
a Smith normal form $G \simeq \mathbb{Z}_s \times \mathbb{Z}_t$ with $s t = V$
and exact orbit size (`Holsm.orbit_smith`, `Holsm.quotient_factors`)

$$
D_N = \frac{s}{\gcd(s, \lvert N \rvert)} \cdot \frac{t}{\gcd(t, \lvert N \rvert)}.
$$

Consequently, for $L_0 > 1$ (so $g > 0$), whenever $D_N$ does not divide $d_b$,
$H_N$ has an eigenvalue strictly inside $(b, b + g)$, and from **any** nonempty
cut $d_b > 0$ and every $h \ge 0$ (`Holsm.Spin.spacing`),

$$
d_{b + h} \ge \min\bigl(D_N,\thinspace d_b + \lfloor h / g \rfloor\bigr).
$$

**2. Uniform Peierls optical kernel and superpolynomial open energy shells.**
For a direction $v \in \mathbb{R}^2$, form the anti-Hermitian Peierls
polarization $Y_v = -\mathrm{i} \sum_{s \in S, a} v \cdot (s + \rho_a) n_{s, a}$,
local current $A_v = [h, Y_v]$, and diamagnetic contact term
$D_v = [Y_v^\dagger, A_v]$. On the square window
$C_R = ([-R, R]^2 \cap \mathbb{Z}^2) \cup \lbrace 0 \rbrace$, put
$H_R = \sum_{x \in C_R} h_x$ and $A_{R, v} = \sum_{x \in C_R} A_{x, v}$, with
retarded multiplier $k(z) = z / (1 + z^2)$ evaluated at
$z = \mathrm{ad}_{H_R} / \nu$. For any translation-invariant algebraic state
$\omega$ on the plane (`Spin.Invariant`), define at $\nu > 0$

$$
F_{\nu, R}(v) = \mathrm{Re}\thinspace \omega\Bigl(
  D_{0, v} - \nu^{-1} \bigl[A_{R, v}^\dagger,\thinspace
    k(\mathrm{ad}_{H_R} / \nu) A_{0, v}\bigr]
\Bigr),
\qquad
F_\nu(v) = \lim_{R \to \infty} F_{\nu, R}(v).
$$

We prove unconditionally that this large-radius limit exists for **every**
translation-invariant algebraic state $\omega$, every $\nu > 0$, and every
$\lVert v \rVert_\infty = 1$ (`Holsm.Spin.state_response`), and agrees with the
per-cell full-current torus formula along any bounded-shape sequence. Call the
two-sided infrared linear-scaling hypothesis (`BM4` in Lean)

$$
0 < \liminf_{\nu \downarrow 0} \frac{F_\nu(v)}{\nu}
  \le \limsup_{\nu \downarrow 0} \frac{F_\nu(v)}{\nu} < \infty
\qquad (v \in \lbrace e_1, e_2 \rbrace).
$$

Suppose a sequence of tori satisfies $\ell(q_i) \to \infty$ (with no
aspect-ratio bound) and carries normalized reference vectors $\Omega_i$ of
exact charge $N_i$ and momentum $k_i$ with
$`\Omega_i \in \mathrm{ran}\thinspace \mathbf{1}_{[0, \varepsilon_i]}(K_i)`$
($\varepsilon_i \to 0$) converging on every fixed local observable to a state
$\omega$ satisfying `BM4`. Then there exists $`c_* > 0`$ such that for every
$E > 0$, $\delta \in (0, 1/2)$, and $d > 0$, all sufficiently large $i$ satisfy
simultaneously for every character $k$ with representative
$u \in \mathbb{R}^2$ of $(k - k_i)$ obeying $\lVert u \rVert_\infty \le c_* E$
(`Holsm.Spin.state_shell`; abstract one-axis lower-slope sector version
`Holsm.torus_shell`):

$$
\dim\Bigl(
  \mathrm{ran}\thinspace \mathbf{1}_{((1 - \delta) E,\thinspace (1 + \delta) E)}(K_i)
  \cap \mathcal{H}_{N_i, k}
\Bigr) \ge V_i^d.
$$

**3. Single-sector extensive counting and low-temperature pressure bounds.**
Assume now only that **one** translation-invariant minimizer $\omega$ of the
energy density $\mathrm{Re}\thinspace \omega(h)$ on the infinite plane
satisfies `BM4` (requiring no convergence of periodic ground states). Then for
every shape bound $D > 0$ there exist $a \in (0, 1)$ and $c, B, u_0 > 0$ such
that every torus $X$ with $\ell(q) \ge L / D$ and every $u \in (0, u_0]$ with
$L u \ge B$ admits a single integer charge sector $q \in \mathbb{Z}$ satisfying
(`Holsm.Spin.state_count`)

$$
\log \dim\Bigl(
  \mathrm{ran}\thinspace \mathbf{1}_{[a u V,\thinspace u V]}(K)
  \cap \ker(Q - q)
\Bigr) \ge c V u^{3/4},
$$

and writing $u = r^4$ (for $r \in (0, r_0]$ with $L r^4 \ge B$), there exist a
single charge $q$ and a single momentum character $k \in \widehat{G}$ with both
$\log d_q \ge c V r^3$ and joint dimension
$d_{q, k} \ge \exp(c V r^3 - \log V)$ (`Holsm.Spin.state_window`).

Independently of any optical hypothesis, the unshifted grand-canonical
pressures $P_X(T) = (T / V) \log \mathrm{Tr}\thinspace e^{-H / T}$ ($T > 0$)
and $P_X(0) = -E_0 / V$ converge along every `Spin.Growing X D` sequence at
each fixed $T \ge 0$ to a **common** thermodynamic pressure $P(T)$ independent
of $D$ and the sequence (`Holsm.Spin.equilibrium`), and $-P(0)$ is attained as
the exact minimum of $\mathrm{Re}\thinspace \omega(h)$ over all
translation-invariant algebraic states (`Holsm.Spin.variational_limit`). Under
`BM4` on one minimizer, we obtain:

* limiting microcanonical entropy density lower bound
  $\liminf_{i \to \infty} \sigma_{X_i}(u) \ge c u^{3/4}$ for $u \in (0, u_0]$
  (`Holsm.Spin.state_entropy`);
* finite-volume pressure increment $P_X(T) - P_X(0) \ge c' T^4$ for
  $T \in (0, T_0]$ and $L T^4 \ge B'$ (`Holsm.Spin.state_finite_pressure`);
* thermodynamic pressure increment $P(T) - P(0) \ge c' T^4$
  (`Holsm.Spin.state_pressure`);
* convexity of $P$ on $[0, \infty)$, one-sided entropy slope bounds
  $`P'_+(T) \ge P'_-(T) \ge c' T^3`$, and limiting Gibbs entropy density lower
  bound $\liminf_{i \to \infty} s_{X_i}(T) \ge c' T^3$
  (`Holsm.Spin.state_equilibrium`).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) specifies 16 comparison targets in the
`Holsm` namespace. [Challenge.lean](Challenge.lean) (985 physical lines,
42,843 bytes) imports only `Mathlib`, shares its public definition preamble
verbatim with [Holsm/Statement.lean](Holsm/Statement.lean), and uses one
`private axiom spec_*` of exact target type per comparison slot.
[Solution.lean](Solution.lean) proves all 16 targets across 292 project modules
without importing `Challenge.lean`, contains zero `sorry` placeholders, and
uses only Lean's three standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`Holsm.torus_orbit`](Challenge.lean#L723) | Rank-free momentum orbit law on all gapped cuts $(-\infty, b]$ and isolated bands $(a, b]$ in an abstract nontrivial fixed-charge torus `FixedTorus`. | [TorusOrbit](Holsm/TorusOrbit.lean#L17) |
| [`Holsm.torus_shell`](Challenge.lean#L747) | Superpolynomial state counts $\ge V_i^b$ in fixed open energy shells $((1 - \delta) E, (1 + \delta) E)$ from finite-volume Peierls response with one positive axial lower slope (`opticalBM`). | [TorusShell](Holsm/TorusShell.lean#L18) |
| [`Holsm.orbit_smith`](Challenge.lean#L767) | Exact orbit-size formula $D_N = (s / \gcd(s, \lvert N \rvert))(t / \gcd(t, \lvert N \rvert))$ from an isomorphism $G \simeq \mathbb{Z}_s \times \mathbb{Z}_t$. | [Smith](Holsm/Smith.lean#L91) |
| [`Holsm.quotient_factors`](Challenge.lean#L778) | Existence of Smith factors $s, t > 0$ with $s t = \lvert G \rvert$ and the orbit-size formula for every finite quotient $q : \mathbb{Z}^2 \twoheadrightarrow G$. | [Factors](Holsm/Factors.lean#L26) |
| [`Holsm.Spin.orbit`](Challenge.lean#L801) | Rank-free momentum orbit law for every exact integer charge sector of a microscopic lattice model `Spin.Model` (including empty sectors). | [SpinOrbit](Holsm/SpinOrbit.lean#L82) |
| [`Holsm.Spin.spacing`](Challenge.lean#L820) | Contrapositive eigenvalue existence inside $(b, b + g)$ when $D_N \nmid d_b$ and counting bound $d_{b + h} \ge \min(D_N, d_b + \lfloor h / g \rfloor)$ for $d_b > 0$, $h \ge 0$ ($L_0 > 1$). | [Spacing](Holsm/Spacing.lean#L67) |
| [`Holsm.Spin.state_response`](Challenge.lean#L838) | Unconditional existence of the large-radius optical response limit `Invariant.optical` for every invariant state, $\nu > 0$, and $\lVert v \rVert_\infty = 1$. | [PlaneKernel](Holsm/PlaneKernel.lean#L64) |
| [`Holsm.Spin.state_shell`](Challenge.lean#L854) | Superpolynomial open-shell multiplicities $\ge V_i^d$ at every allowed momentum with $\lVert u \rVert_\infty \le c_* E$ from ordinary local convergence to a `BM4` state. | [StateResults](Holsm/StateResults.lean#L22) |
| [`Holsm.Spin.state_count`](Challenge.lean#L872) | Single-charge-sector extensive log-count bound $\log d_q \ge c V u^{3/4}$ inside $[a u V, u V]$ for $L u \ge B$ from one `BM4` energy-density minimizer. | [StateResults](Holsm/StateResults.lean#L34) |
| [`Holsm.Spin.state_window`](Challenge.lean#L888) | Joint single-charge and single-momentum lower bound $\log d_q \ge c V r^3$ and $d_{q, k} \ge \exp(c V r^3 - \log V)$ inside $[a r^4 V, r^4 V]$ for $L r^4 \ge B$. | [SpinWindow](Holsm/SpinWindow.lean#L53) |
| [`Holsm.Spin.state_entropy`](Challenge.lean#L902) | Lower bound $c u^{3/4}$ on the extended-real $\liminf$ of the per-cell microcanonical entropy density on $[0, u V]$ for bounded-shape growing tori. | [SpinEntropy](Holsm/SpinEntropy.lean#L34) |
| [`Holsm.Spin.state_finite_pressure`](Challenge.lean#L913) | Finite-volume pressure increment $P_X(T) - P_X(0) \ge c T^4$ for $T \in (0, T_0]$ and $L T^4 \ge B$. | [StateResults](Holsm/StateResults.lean#L42) |
| [`Holsm.Spin.equilibrium`](Challenge.lean#L924) | Unconditional existence of a single common thermodynamic pressure $P(T)$ ($T \ge 0$) independent of shape bound $D$ and growing sequence. | [SpinLimit](Holsm/SpinLimit.lean#L98) |
| [`Holsm.Spin.variational_limit`](Challenge.lean#L936) | Exact attainment of $-P(0)$ as the minimum of $\mathrm{Re}\thinspace \omega(h)$ over all translation-invariant algebraic states $\omega$. | [PressureMinimum](Holsm/PressureMinimum.lean#L74) |
| [`Holsm.Spin.state_pressure`](Challenge.lean#L950) | Common thermodynamic pressure with quartic low-temperature increment $P(T) - P(0) \ge c T^4$ for $T \in (0, T_0]$. | [StateResults](Holsm/StateResults.lean#L49) |
| [`Holsm.Spin.state_equilibrium`](Challenge.lean#L970) | Convexity of $P$ on $[0, \infty)$, quartic pressure increment, one-sided entropy slope bounds $`c T^3 \le P'_-(T) \le P'_+(T)`$, and Gibbs entropy density lower bound $\liminf s_{X_i}(T) \ge c T^3$. | [SpinEntropy](Holsm/SpinEntropy.lean#L48) |

## Reading the specification

| Component | Meaning |
| --- | --- |
| [Spectral subspaces and translations](Challenge.lean#L24) | `rot`, `bracket`, `energy`, `levels` (span of eigenvectors in $I \subset \mathbb{R}$, basis-independent), `PositiveH`, `band`, and `Translations` (unitary representation of $G$). |
| [Lattice geometry and reciprocal mesh](Challenge.lean#L65) | `Plane = ℝ × ℝ` with maximum norm, `Shortest` lifts, `NoWrap q R` ($\ell(q) \ge R$), `growing` ($\ell(q_i) \to \infty$), `patch`, and `mesh`. |
| [Rank-free orbit law](Challenge.lean#L105) | `countAt`, `vacant` (empty open gap $`(b, b + g)`$), `orbitSize` ($`\lvert N \widehat{G} \rvert`$), `OrbitLaw`, and abstract sector hypothesis `FixedTorus`. |
| [Peierls optical response](Challenge.lean#L161) | Spectral multiplier `mult` with `kernel z = z / (1 + z^2)`, `Ward.polarization`, `Ward.kubo`, `uniformResponse`, `opticalBM`, `Crystal`, and `BM4`. |
| [Microscopic tensor-product model](Challenge.lean#L337) | `Spins σ I = EuclideanSpace ℂ (I → σ)`, unital star homomorphism `onSites`, `Spin.Model`, `Spin.Period`, `Spin.Torus` (`H`, `Q`, `E₀`, `K`, `count`, `joint`, `pressure`, `probability`, `gibbs`, `entropy`), `Spin.Growing`, `slice`, `Spin.Reference`, `Spin.Invariant`, `meter`, and `Invariant.optical`. |

Independent exact rational and integer stress tests in
[`scripts/finite.py`](scripts/finite.py) (standard library only, deterministic,
no randomness) check 136,704 hard-core configurations across 4 periodic and
tilted tori (8,236 translation orbits, 270 cuts, 109,812 momentum equalities),
162 rational two-level optical-kernel identities, 216 strict open-shell
crossings, 16,281 exact discrete momentum decompositions, and 288 exact
boundary-threshold, insertion, entropy, and pressure rescaling checks.

## How the proof works

1. **Rank-free momentum orbit law.** Shifting the Hamiltonian puts the low
   block in $[0, b]$ and the high block in $[b + g, \infty)$. Repeated finite-time
   averaging (`Cut.cross`) contracts off-diagonal blocks across the cut by
   $2^{-k}$ without any rank factor, while finite-speed propagation (`Holsm/Cone.lean`)
   separates the two edges of a strip transverse to a short primitive winding
   into commuting unitaries $U(t), Z(t)$. At $t = 2\pi$, exact charge
   integrality gives $\lVert [P, U Z] \rVert \le \varepsilon$, and two-edge
   energy telescoping (`Holsm/Energy.lean`) rules out any unit vector in $P$
   escaping almost completely above the cut, yielding injectivity of the
   momentum-shifted projection without a polar replacement or a basis sum.
   Decomposing arbitrary characters into short windings and applying Smith
   normal form yields `torus_orbit`, `Spin.orbit`, and `Spin.spacing`.
2. **Optical kernel localization and longitudinal Ward identity.** Compact
   real-time Neumann approximants $k_n(z) = k(z)(1 - d(z)^n)$ with
   $d(z) = 1 - (1 + z^2) \lvert \eta(z) \rvert^2 / 4 \in [0, 15/16]$ (a
   nonnegative three-term time-translate combination) yield volume-uniform
   spatial tails at fixed $\nu > 0$, proving existence of `Invariant.optical`
   and agreement with full-current torus tests. Finite-volume charge continuity
   with dipole-preserving barycentric stencils (`Holsm/Stencil.lean`),
   complex continuation, and half-disk harmonic barriers (`Holsm/Barrier.lean`)
   propagate infrared axial slopes to finite momenta $p \sim \gamma r$.
3. **Open-shell superpolynomial counting.** Asymmetric finite-time multipliers
   isolate positive energy transfers $[a r, b r]$ without inversion symmetry.
   Three successive cold-vector screenings (`Holsm/Screen.lean`,
   `Holsm/Combination.lean`) preserve a positive joint signal on one reference
   vector. Decomposing the target relative momentum into $m + 1$ discrete
   increments with $O(V)$ free pair choices per step, crossing $E$ into
   $((1 - \delta) E, (1 + \delta) E)$, and bounding overlaps via Parseval and
   commutator row sums (`Holsm/Across.lean`, `Holsm/Beam.lean`) contradicts
   rank $\le V^m$.
4. **Single-minimizer extensive counting.** An arbitrary translation-invariant
   minimizer $\omega$ is realized via an ultralimit GNS representation
   (`Holsm/StateSpace.lean`). Periodic repetition of normalized two-Kraus
   Cayley-step operations (`Holsm/CayleyStep.lean`, `Holsm/Stability.lean`)
   derives the exact local ground-state inequality
   $\omega(X^\dagger [D_{\mathrm{loc}}, X]) \ge 0$ including all crossing
   bonds. Inside a large auxiliary region, resolvent-saturated localized
   charge-packet operators $B_x = (1 - X_x)^{-1} - 1$ filtered to $[a r, b r]$
   produce $O(V_{\mathrm{aux}} r)$ squared norm and commutator row bound
   $R / r^2$. Averaging placements of a fixed target torus and resetting the
   copy to a target ground state bounds the lifted target Hamiltonian by
   $K_{\mathrm{aux}} + 2 J L$ (`Holsm/Reset.lean`), extracting a single-charge
   seed below $4 J L$ (`Holsm/Seed.lean`). Forward and Buchholz-type descent
   iterations (`Holsm/Packing.lean`, `Holsm/Steps.lean`) yield dimension
   $\ge 2^{\lfloor \kappa V r^3 \rfloor}$ inside $[a r^4 V, r^4 V]$.
5. **Thermodynamic pressure, variational identity, and entropy bounds.**
   Disjoint packing by Euclidean nearest fundamental domains yields
   one-sided subadditivity of the unshifted pressure and convergence along all
   `Growing X D` sequences, with interleaving proving independence of $D$
   (`Holsm/SpinLimit.lean`). Periodizing any invariant state and averaging
   periodic ground states establish $-P(0) = \min_\omega \mathrm{Re}\thinspace \omega(h)$
   (`Holsm/PressureMinimum.lean`). Restricting the partition function to the
   single-sector count gives $P_X(T) - P_X(0) \ge c' T^4$, and the finite-size
   Boltzmann supporting-line inequality $P_X(S) \ge P_X(T) + (S - T) s_X(T)$
   ($T > 0$, $S \ge 0$) yields convexity on $[0, \infty)$ and the $c' T^3$
   one-sided derivative and Gibbs entropy bounds without interchanging
   $\partial_T$ with the thermodynamic limit.

See [docs/Proof.md](docs/Proof.md) for the module-by-module proof guide.

## Scope and limitations

* **Existence of metallic models:** the theorems are structural implications of
  the infrared optical hypothesis `BM4` (and `opticalBM`); they do not prove
  that a concrete lattice Hamiltonian realizes `BM4`, nor does existence of an
  energy-density minimizer imply `BM4`.
* **Periodic shells vs. infinite-plane multiplicity:** `Holsm.Spin.state_shell`
  and `Holsm.torus_shell` establish superpolynomial dimensions on finite
  periodic tori (allowing the volume threshold to depend on $E, \delta, d$, and
  the sequence), and do not treat infinite-plane Haar multiplicity, shrinking
  energy shells at prescribed rates, or lower bounds on the number of distinct
  eigenvalues.
* **Thermodynamic and real-frequency questions:** no claim is made on
  optimality of $L u \ge B$, the limiting filling of the selected integer
  charge sector $q$, pointwise real-frequency optical conductivity,
  positive-temperature DC transport, or pointwise specific-heat lower bounds.

## Verification

Offline source, metadata, and manifest integrity can be verified without
invoking Lean:

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

Full single-pass verification and dual-kernel Lake Comparator replay
(Lean 4.36.0 default kernel and `con-ron --jobs=2 --verified`) were executed on
a dedicated x86_64 Linux host (`1,083 s` total, `0` warnings, `79,455`
declarations accepted by `con-ron` in `20.01 s` and by Lean's default kernel in
`176.13 s`, peak comparator RSS `7.83 GiB`). See
[docs/Verification.md](docs/Verification.md) for the full reproduction
commands, exact timings, memory footprints, `PalomarSubmission` static-check
results, and SHA-256 manifests.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex developed the formal
proofs, exact finite checks, and verification scripts. Two auxiliary analytical
modules (`Holsm/Cone.lean` and `Holsm/Barrier.lean`) adapt the finite-speed
propagation and half-disk barrier estimates from the companion Apache-2.0
repository [`takkyu2/master-pinch-lean`](https://github.com/takkyu2/master-pinch-lean)
(Zenodo Concept DOI [10.5281/zenodo.25613878](https://doi.org/10.5281/zenodo.25613878)),
with no Lake package dependency. Citation metadata is given in
[CITATION.cff](CITATION.cff), Palomar v0.4 metadata in
[formalization.yaml](formalization.yaml), and a manual preflight workflow in
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml).
