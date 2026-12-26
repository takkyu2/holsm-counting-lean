module

public import Holsm.PlaneKernel

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {ω : Invariant σ}
variable {D : ℝ} {b : ℕ → Reference A}

/-- Open shells under ordinary local convergence to a metallic state. -/
theorem state_shell [Nonempty σ] (g : growing (fun i => (b i).p.q))
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (b i).Ω ∈ levels (b i).K (Icc 0 (ε i)))
    (ll : ω.localLimit b) (hb : BM4 (ω.optical A)) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ d > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (b i).p.G ℂ, ∀ u : Plane, ‖u‖ ≤ c*E →
      (∀ z : Site, (k - (b i).k) ((b i).p.q z) = phase (pairing u (xy z)) 1) →
      vol (b i).p.G ^ d ≤
        (countAt (b i).K ((b i).X.T (b i).N) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) :=
  shell g hu he (Invariant.limit_rep ll) (Invariant.bm_rep (optical_iff.mp hb))

/-- Log count in a positive energy-density window and one integer charge. -/
theorem state_count [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ a c B u₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side X.p.G*u →
        ∃ q : ℤ, c*vol X.p.G*u^((3:ℝ)/4) ≤
          Real.log (X.count q (a*u*vol X.p.G) (u*vol X.p.G)) :=
  count (Invariant.min_rep h) (Invariant.bm_rep (optical_iff.mp hb)) hd

/-- Pressure increment compared to the actual bottom in the same box. -/
theorem state_finite_pressure [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ c B T₀ : ℝ, 0 < c ∧ 0 < B ∧ 0 < T₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ T ∈ Ioc (0:ℝ) T₀, B ≤ side X.p.G*T^4 →
        c*T^4 ≤ X.pressure T - X.pressure 0 :=
  finite_pressure (Invariant.min_rep h) (Invariant.bm_rep (optical_iff.mp hb)) hd

/-- Common pressure for every bounded shape, with its low-temperature lower bound. -/
theorem state_pressure [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀, c*T^4 ≤ P T-P 0 :=
  pressure (Invariant.min_rep h) (Invariant.bm_rep (optical_iff.mp hb))

end Spin

end Holsm
