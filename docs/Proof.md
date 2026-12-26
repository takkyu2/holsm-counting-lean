# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md)

This guide maps the mathematical proof of all 16 comparison targets in
[comparator.json](../comparator.json) to their Lean modules under
[`Holsm/`](../Holsm/). Every public declaration lives in the `Holsm`
namespace, with microscopic lattice definitions and theorems under
`Holsm.Spin`. [Challenge.lean](../Challenge.lean) and
[Holsm/Statement.lean](../Holsm/Statement.lean) share the exact same public
definition preamble, while [Solution.lean](../Solution.lean) imports the
complete 292-module proof closure without importing `Challenge.lean`.

## 1. Microscopic lattice data and geometry

* **Tensor-product algebra and locality.**
  [`Holsm/Statement.lean`](../Holsm/Statement.lean#L337) defines
  `Spins σ I = EuclideanSpace ℂ (I → σ)` and the unital star homomorphism
  `Spin.onSites` extending a local matrix by the identity on all spectator
  sites. [`Holsm/TensorCell.lean`](../Holsm/TensorCell.lean) and
  [`Holsm/OnSites.lean`](../Holsm/OnSites.lean) prove composition of site
  embeddings and exact commutation on disjoint images.
  [`Holsm/Atomic.lean`](../Holsm/Atomic.lean) lifts single-cluster charge
  conservation $[h, \sum_{s \in S, a} n_{s, a}] = 0$ to global commutation
  $[H, Q] = 0$ on every torus `Spin.Torus`.
* **Quotients, shortest lifts, and nearest domains.**
  On $\mathbb{R}^2$, distances use the maximum norm $\lVert \cdot \rVert_\infty$.
  [`Holsm/Shortest.lean`](../Holsm/Shortest.lean),
  [`Holsm/Growing.lean`](../Holsm/Growing.lean),
  [`Holsm/MeshSize.lean`](../Holsm/MeshSize.lean), and
  [`Holsm/PeriodArea.lean`](../Holsm/PeriodArea.lean) construct shortest lifts,
  effective transverse length $\mathcal{B} = V / (1 + \lVert d \rVert_\infty)$,
  and reciprocal-mesh counts for arbitrary (including tilted or elongated)
  finite quotients $q : \mathbb{Z}^2 \twoheadrightarrow G$. For spatial cutting
  and disjoint tiling, [`Holsm/Nearest.lean`](../Holsm/Nearest.lean) selects
  Euclidean nearest representatives with lexicographic tie-breaking (whose
  maximum norm is at most twice that of a shortest lift).
* **Sector compression.**
  [`Holsm/Slice.lean`](../Holsm/Slice.lean) and
  [`Holsm/SpinSymmetry.lean`](../Holsm/SpinSymmetry.lean) verify that every
  local term, orbital charge, and translation unitary leaves each exact integer
  charge eigenspace `sector X.Q N` invariant, so orthogonal compression
  `slice` commutes with products and star operations on all required factors.

## 2. Rank-free Lieb–Schultz–Mattis momentum counting

### 2.1. Repeated finite-time filtering and separated strip edges

* [`Holsm/SpectralCut.lean`](../Holsm/SpectralCut.lean) shifts the Hamiltonian
  so that the spectral projection $P = \mathbf{1}_{(-\infty, b]}(H)$ puts the
  low block in $[0, b]$ and the complementary high block in $[b + g, \infty)$,
  treating cuts below $-\lVert H \rVert$ directly.
* [`Holsm/Average.lean`](../Holsm/Average.lean) and
  [`Holsm/Cut.lean`](../Holsm/Cut.lean) prove the Sylvester inequality
  $g \lVert Y \rVert \le \lVert [H, Y] \rVert$ for off-diagonal blocks
  $Y = (1 - P) Y P$ without any dimension factor or resolvent integral. Applying
  the finite-time average
  $\mathcal{M}_T X = T^{-1} \int_0^T e^{\mathrm{i} t H} X e^{-\mathrm{i} t H}\thinspace dt$
  with $T g \ge 4$ contracts the off-diagonal block by at least $1 / 2$ per
  step; $k$ iterations reduce both off-diagonal blocks of a strip charge to at
  most $2^{-k} V J$ within total time horizon $k T$.
* [`Holsm/Cone.lean`](../Holsm/Cone.lean) (adapting `Pinch.Defs`,
  `Pinch.Evolution`, and `Pinch.Range` from `takkyu2/master-pinch-lean`)
  proves the Lieb–Robinson finite-speed commutator bound via a
  distance-weighted maximum and Grönwall's inequality.
* [`Holsm/Seams.lean`](../Holsm/Seams.lean) and
  [`Holsm/Flow.lean`](../Holsm/Flow.lean) split a strip transverse to a short
  primitive winding into separated left and right edge neighborhoods, yielding
  commuting unitaries $U(t)$ and $Z(t)$ whose product tracks the bare strip
  rotation uniformly for $t \in [0, 2\pi]$ with error
  $\varepsilon = 2\pi (2 V J 2^{-k} + 2\thinspace \mathrm{tailBound}(J, V, L, k T))$.
  At $t = 2\pi$, exact charge integrality $e^{2 \pi \mathrm{i} n_i} = 1$ gives
  $\lVert [P, U Z] \rVert \le \varepsilon$.
  [`Holsm/Scales.lean`](../Holsm/Scales.lean) chooses $T = 4 / g$,
  $k = \lceil 32 \log L \rceil$, and $M = \lceil L^4 \rceil$ at
  $g \ge C (\log L) / L$ to force $\varepsilon \le L^{-8}$.

### 2.2. Two-edge telescoping, continuous transport, and orbit composition

* [`Holsm/Energy.lean`](../Holsm/Energy.lean) exploits $[U, Z] = 0$ and
  $[Z, U^\dagger H U - H] = 0$ to prove the exact telescoping identity
  $\mathcal{E}(U^{j + 1} x) - \mathcal{E}(U^j x) = \mathcal{E}((U Z)^j U x) - \mathcal{E}((U Z)^j x)$
  on a single vector $x$. If $\lVert P U x \rVert \le 2 r$ for a unit vector
  $P x = x$, summing over $j < M$ contradicts the operator norm bound on $H$,
  forcing $\lVert P U x \rVert > 2 r$ without any rank bound or polar
  replacement.
* [`Holsm/Ramp.lean`](../Holsm/Ramp.lean), [`Holsm/Path.lean`](../Holsm/Path.lean),
  [`Holsm/Momentum.lean`](../Holsm/Momentum.lean), and
  [`Holsm/Transfer.lean`](../Holsm/Transfer.lean) multiply $U(t)$ by the linear
  charge ramp so the rotated projection $P_t$ almost commutes with every
  translation (up to $2 V \varepsilon \le r / 2$). Connectedness transports
  approximate momentum subspaces across $[0, 2\pi]$; undoing the ramp shifts
  momentum by $N p$ while `no_escape` preserves injectivity, giving
  $m_b(k) \le m_b(k + N p)$ and hence equality around the finite cycle.
* [`Holsm/Primitive.lean`](../Holsm/Primitive.lean),
  [`Holsm/Orbit.lean`](../Holsm/Orbit.lean),
  [`Holsm/Islands.lean`](../Holsm/Islands.lean),
  [`Holsm/TorusOrbit.lean`](../Holsm/TorusOrbit.lean), and
  [`Holsm/SpinOrbit.lean`](../Holsm/SpinOrbit.lean) generate $\widehat{G}$ by
  short windings, compose exact equalities without error accumulation,
  subtract initial counts for isolated bands $(a, b]$, and handle empty
  charge sectors in `Spin.orbit`.
* [`Holsm/Smith.lean`](../Holsm/Smith.lean) and
  [`Holsm/Factors.lean`](../Holsm/Factors.lean) prove `orbit_smith` and
  `quotient_factors` from the Smith normal form of $\ker q \subset \mathbb{Z}^2$
  (plus `tilted_orbit` for cyclic quotients with $q(\ell, 1) = 0$).
  [`Holsm/Spacing.lean`](../Holsm/Spacing.lean) deduces `Spin.spacing` by
  orthogonality of each newly discovered eigenvector inside $(b, b + g)$.

## 3. Uniform Peierls optical kernel and longitudinal Ward identity

* **Existence and torus equivalence.**
  [`Holsm/Damped.lean`](../Holsm/Damped.lean),
  [`Holsm/Neumann.lean`](../Holsm/Neumann.lean), and
  [`Holsm/TimeContraction.lean`](../Holsm/TimeContraction.lean) introduce the
  compact-time filter $\eta(z) = \int_0^1 e^{-t} e^{\mathrm{i} t z}\thinspace dt$
  and residual
  $d(z) = 1 - (1 + z^2) \lvert \eta(z) \rvert^2 / 4 \in [0, 15/16]$, which is a
  nonnegative three-term combination of time translates $0, \pm 1$. The
  approximants $k_n(z) = k(z)(1 - d(z)^n)$ have time support growing linearly
  in $n$ with operator norm decaying as $(15/16)^n$.
  [`Holsm/KernelUniform.lean`](../Holsm/KernelUniform.lean),
  [`Holsm/RadiusLimit.lean`](../Holsm/RadiusLimit.lean),
  [`Holsm/Roll.lean`](../Holsm/Roll.lean),
  [`Holsm/SignalLimit.lean`](../Holsm/SignalLimit.lean), and
  [`Holsm/PlaneKernel.lean`](../Holsm/PlaneKernel.lean) prove `state_response`
  (unconditional convergence of `ω.response A R s v` as $R \to \infty$ for
  every invariant state, $s > 0$, $\lVert v \rVert_\infty = 1$) and equality
  with the unmasked full-current torus limit.
  [`Holsm/PeierlsKernel.lean`](../Holsm/PeierlsKernel.lean) proves
  `BM4.zero` ($F_\nu(v) \to 0$ as $\nu \downarrow 0$) and `BM4.optical`.
  [`Holsm/Lehmann.lean`](../Holsm/Lehmann.lean) and
  [`Holsm/FullCurrent.lean`](../Holsm/FullCurrent.lean) supply the alternative
  exact-ground-state Lehmann-sum interface (`crystal_shell`).
* **Longitudinal Ward identity and dipole stencils.**
  [`Holsm/Ward.lean`](../Holsm/Ward.lean),
  [`Holsm/Longitudinal.lean`](../Holsm/Longitudinal.lean), and
  [`Holsm/Infrared.lean`](../Holsm/Infrared.lean) convert the zero-momentum
  Peierls response into a long-wavelength longitudinal density test with
  Parseval error control for quasi-ground vectors
  $`\Omega_i \in \mathrm{ran}\thinspace \mathbf{1}_{[0, \varepsilon_i]}(K_i)`$.
  [`Holsm/Stencil.lean`](../Holsm/Stencil.lean) and
  [`Holsm/Intracell.lean`](../Holsm/Intracell.lean) interpolate each intracell
  position $\rho_a$ onto $0, e_1, e_2$ with barycentric weights
  $`(1 - \rho_{a, 1} - \rho_{a, 2}, \rho_{a, 1}, \rho_{a, 2})`$, preserving
  total charge and both dipole components exactly.
* **Complex continuation and half-disk barriers.**
  [`Holsm/Continuation.lean`](../Holsm/Continuation.lean),
  [`Holsm/Barrier.lean`](../Holsm/Barrier.lean) (adapting `Pinch.Barrier` and
  `Pinch.WeightedBarrier` from `takkyu2/master-pinch-lean`),
  [`Holsm/Bootstrap.lean`](../Holsm/Bootstrap.lean), and
  [`Holsm/Optics.lean`](../Holsm/Optics.lean) extend the finite-time
  symmetrized response to the complex disk and derive scale-dependent bounds at
  $p \sim \gamma r$.
  [`Holsm/Calibration.lean`](../Holsm/Calibration.lean) and
  [`Holsm/Anchor.lean`](../Holsm/Anchor.lean) use the asymmetric multiplier
  $z (z - \varepsilon (1 + z^2)) (1 + z)^2 \lvert \eta(z) \rvert^6$ to isolate
  a fixed positive transfer band $[a r, b r]$ without inversion symmetry.

## 4. Superpolynomial state counts in open energy shells

* [`Holsm/SpinReference.lean`](../Holsm/SpinReference.lean),
  [`Holsm/SpinProbe.lean`](../Holsm/SpinProbe.lean), and
  [`Holsm/TorusShell.lean`](../Holsm/TorusShell.lean) connect ordinary local
  convergence of low-energy reference vectors to the optical bounds.
* [`Holsm/Cold.lean`](../Holsm/Cold.lean),
  [`Holsm/Screen.lean`](../Holsm/Screen.lean),
  [`Holsm/Subdivision.lean`](../Holsm/Subdivision.lean),
  [`Holsm/Combination.lean`](../Holsm/Combination.lean), and
  [`Holsm/Through.lean`](../Holsm/Through.lean) apply three successive
  smooth two-outcome spectral screenings to preserve a positive joint signal
  (at least $20 c r^3$ from $32 c r^3$) on a single reference vector, allowing
  mixed limiting states.
* [`Holsm/Tuning.lean`](../Holsm/Tuning.lean) and
  [`Holsm/Sparse.lean`](../Holsm/Sparse.lean) choose $m \ge d$,
  $r = E / (8 b (m + 1))$, and $c_* = \rho / (8 b)$ so that $E + 2 b r < (1 + \delta) E$,
  and decompose the target relative character into $m + 1$ discrete steps with
  of order $V$ free pair choices per step.
* [`Holsm/Across.lean`](../Holsm/Across.lean),
  [`Holsm/Beam.lean`](../Holsm/Beam.lean),
  [`Holsm/Coupled.lean`](../Holsm/Coupled.lean),
  [`Holsm/Shell.lean`](../Holsm/Shell.lean),
  [`Holsm/SpinShell.lean`](../Holsm/SpinShell.lean), and
  [`Holsm/StateResults.lean`](../Holsm/StateResults.lean) project onto the
  first crossing of $E$ inside $((1 - \delta) E, (1 + \delta) E)$, bound
  overlaps via Parseval and commutator row sums, and upgrade convergence along
  arbitrary sequences to a uniform volume threshold over all allowed momenta in
  the cone (`torus_shell` and `Spin.state_shell`).

## 5. Extensive single-sector counting from one plane minimizer

* **GNS representation and local stability.**
  [`Holsm/FiniteStates.lean`](../Holsm/FiniteStates.lean),
  [`Holsm/StateNet.lean`](../Holsm/StateNet.lean),
  [`Holsm/GNSLocal.lean`](../Holsm/GNSLocal.lean), and
  [`Holsm/StateSpace.lean`](../Holsm/StateSpace.lean) realize an arbitrary
  translation-invariant algebraic state $\omega$ on a single Hilbert space via
  an ultralimit along finite subsets of $\mathbb{Z}^2$.
  [`Holsm/Repeat.lean`](../Holsm/Repeat.lean),
  [`Holsm/Competitor.lean`](../Holsm/Competitor.lean),
  [`Holsm/Variation.lean`](../Holsm/Variation.lean),
  [`Holsm/CayleyStep.lean`](../Holsm/CayleyStep.lean),
  [`Holsm/Stability.lean`](../Holsm/Stability.lean), and
  [`Holsm/Ground.lean`](../Holsm/Ground.lean) perturb $\omega$ by periodic
  averages of normalized two-Kraus Cayley operations
  $(1 - t^2 X^\dagger X)(1 + t^2 X^\dagger X)^{-1}$ and
  $2 t X (1 + t^2 X^\dagger X)^{-1}$ to prove
  $\omega(X^\dagger [D_{\mathrm{loc}}, X]) \ge 0$ (including all crossing
  bonds) and construct a finite-dimensional positive local generator.
* **Auxiliary region, saturated packets, and target reset.**
  [`Holsm/PlaneLimit.lean`](../Holsm/PlaneLimit.lean) and
  [`Holsm/PhysicalTile.lean`](../Holsm/PhysicalTile.lean) restrict the electric
  field to an interior square of positive area fraction inside a growing
  auxiliary region while holding the target torus fixed.
  [`Holsm/Tent.lean`](../Holsm/Tent.lean),
  [`Holsm/Envelope.lean`](../Holsm/Envelope.lean),
  [`Holsm/Cap.lean`](../Holsm/Cap.lean),
  [`Holsm/Saturation.lean`](../Holsm/Saturation.lean),
  [`Holsm/Bright.lean`](../Holsm/Bright.lean), and
  [`Holsm/PatchRow.lean`](../Holsm/PatchRow.lean) build Lipschitz-tent
  autocorrelation charge packets $Q_{x, r}$, skew-adjoint drives
  $`X_x = \alpha \sqrt{r}\thinspace j(\mathrm{ad}_H / r) Q_{x, r}`$, resolvent
  caps $B_x = (1 - X_x)^{-1} - 1$, and band-filtered raising operators
  $`A_x = g(\mathrm{ad}_H / r) B_x`$ achieving total interior squared norm
  $`\Omega(V_{\mathrm{aux}} r)`$ and commutator row bound $R / r^2$.
  [`Holsm/Place.lean`](../Holsm/Place.lean),
  [`Holsm/Reset.lean`](../Holsm/Reset.lean),
  [`Holsm/Deposit.lean`](../Holsm/Deposit.lean), and
  [`Holsm/Seed.lean`](../Holsm/Seed.lean) average the target placement, use
  rank-one matrix units $|v\rangle\langle i|$ resetting the copy to a target
  ground vector to prove $\phi(K) \le K_{\mathrm{aux}} + 2 J L$, and extract
  a single-charge seed $\psi \in \mathrm{ran}\thinspace \mathbf{1}_{[0, 4 J L]}(K) \cap \ker(Q - q)$
  carrying weight $\ge S_0 V r \lVert \psi \rVert^2$.
* **Forward–descent packing and single-momentum splitting.**
  [`Holsm/Frame.lean`](../Holsm/Frame.lean),
  [`Holsm/Iteration.lean`](../Holsm/Iteration.lean),
  [`Holsm/Descent.lean`](../Holsm/Descent.lean),
  [`Holsm/Packing.lean`](../Holsm/Packing.lean),
  [`Holsm/Steps.lean`](../Holsm/Steps.lean),
  [`Holsm/Extensive.lean`](../Holsm/Extensive.lean),
  [`Holsm/Density.lean`](../Holsm/Density.lean),
  [`Holsm/OneMomentum.lean`](../Holsm/OneMomentum.lean), and
  [`Holsm/SpinWindow.lean`](../Holsm/SpinWindow.lean) take $k > 2 b / a$,
  $\kappa = S_0 / (4 k R)$, $m = \lfloor \kappa V r^3 \rfloor$, and $n = k m$
  to bound forward products of length $m$ in total squared norm from below by $(2 n R')^m \lVert \psi \rVert^2$
  and reverse overlap per basis vector from above by $(n R')^m \lVert \psi \rVert^2$,
  yielding dimension $\ge 2^m$ in $[a r^4 V, r^4 V]$ and, by decomposing over
  the $V$ translation characters, `Spin.state_count` and `Spin.state_window`.

## 6. Thermodynamic pressure, zero-temperature attainment, and entropy

* **Unconditional common pressure.**
  [`Holsm/SpinCover.lean`](../Holsm/SpinCover.lean),
  [`Holsm/Copies.lean`](../Holsm/Copies.lean),
  [`Holsm/Peierls.lean`](../Holsm/Peierls.lean),
  [`Holsm/Tiled.lean`](../Holsm/Tiled.lean), and
  [`Holsm/SpinLimit.lean`](../Holsm/SpinLimit.lean) pack a large nearest
  fundamental domain of side $L'$ by disjoint copies of a smaller one of side
  $L$ with boundary and omitted-site discrepancy $O(n L + L L')$, proving
  $P_X(T) \le P_{X'}(T) + O_T(1 / L + L / L')$, convergence along every
  `Growing X D` sequence, and shape-bound independence by alternating two
  sequences (`Spin.equilibrium`).
* **Zero-temperature variational identity.**
  [`Holsm/DensityLower.lean`](../Holsm/DensityLower.lean) bounds
  $-P_X(0) \le \mathrm{Re}\thinspace \omega(h) + 1288 J^2 (2 \lVert h \rVert) / L$
  for every invariant state $\omega$ by periodizing its restriction to a
  nearest fundamental domain.
  [`Holsm/AveragedState.lean`](../Holsm/AveragedState.lean) and
  [`Holsm/PressureMinimum.lean`](../Holsm/PressureMinimum.lean) average
  normalized periodic ground vectors over translations and take an ultralimit
  cluster point attaining $\mathrm{Re}\thinspace \omega(h) = -P(0)$
  (`Spin.variational_limit`).
* **Low-temperature pressure increment and entropy bounds.**
  [`Holsm/Thermodynamics.lean`](../Holsm/Thermodynamics.lean) and
  [`Holsm/SpinEntropy.lean`](../Holsm/SpinEntropy.lean) restrict the thermal
  trace to the states from `Spin.state_window` to prove `Spin.state_entropy`,
  `Spin.state_finite_pressure`, and `Spin.state_pressure`.
  [`Holsm/Boltzmann.lean`](../Holsm/Boltzmann.lean) proves the exact finite-size
  supporting-line inequality $P_X(S) \ge P_X(T) + (S - T) s_X(T)$ for all
  $T > 0$ and $S \ge 0$ (including $S = 0$), and
  [`Holsm/ConvexPressure.lean`](../Holsm/ConvexPressure.lean) passes to the
  pointwise limit to deduce convexity on $[0, \infty)$, the one-sided entropy
  derivative bounds $`c T^3 \le P'_-(T) \le P'_+(T)`$, and
  $\liminf_{i \to \infty} s_{X_i}(T) \ge c T^3$ without exchanging $\partial_T$
  with the thermodynamic limit (`Spin.state_equilibrium`).
