module

public import Holsm.SignalLimit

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

/-- Uniform periodic current measurement in the restriction of the
plane state, including the whole current at both ends. -/
def Invariant.finite (ω : Invariant σ) (X : Torus A) (s : ℝ) (v : Plane) :=
  let Y := ∑ i, X.current v i
  (ω.value (cell X.p 0) (meter X.herm (∑ i, X.contact v i) Y Y s)).re / vol X.p.G

section
variable [Nonempty σ] {D s : ℝ} {v : Plane} {X : ℕ → Torus A}

/-- The two microscopic definitions of the uniform response agree
independently of the shape bound and the sequence of growing tori. -/
theorem state_optical (ω : Invariant σ) (hs : 0 < s) (hv : ‖v‖ = 1) :
    Tendsto (fun R => ω.response A R s v) atTop (𝓝 (ω.optical A s v)) ∧
    ∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D →
      Tendsto (fun i => ω.finite (X i) s v) atTop (𝓝 (ω.optical A s v)) := by
  have hh (d : ℝ) (Y : ℕ → Torus A) (hy : Growing Y d) :
      Tendsto (fun R => ω.response A R s v) atTop (𝓝 (ω.optical A s v)) ∧
      Tendsto (fun i => ω.finite (Y i) s v) atTop (𝓝 (ω.optical A s v)) := by
    obtain ⟨L,hf,hR⟩ := hy.kubo_limits ω.representation hs hv
    simp only [ω.resp_rep] at hR
    have he : ω.optical A s v = L := hR.limUnder_eq
    rw [he]
    refine ⟨hR,hf.congr' (Eventually.of_forall fun i => ?_)⟩
    simp only [Torus.signal,energy,ω.recovers_all,Invariant.finite]
  obtain ⟨d,Y,hy⟩ := regular_sequence A
  exact ⟨(hh d Y hy).1,fun d Y h => (hh d Y h).2⟩

lemma optical_iff : BM4 (ω.optical A) ↔ ω.metallic A := by
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht u hu
    exact (state_optical ω ht (by rcases hu with rfl|rfl <;> simp)).1
  · rintro ⟨L,hl,h⟩
    obtain ⟨a,b,ha,hb,hg⟩ := bm4_iff.mp hl
    refine bm4_iff.mpr ⟨a,b,ha,hb,?_⟩
    filter_upwards [hg,h] with t ht hh u hu
    have he : ω.optical A t u = L t u := (hh u hu).limUnder_eq
    rw [he]
    exact ht u hu

end

/-- Existence of the large-radius response at fixed positive frequency. -/
theorem state_response [Nonempty σ] (ω : Invariant σ) (A : Model σ ι) (s : ℝ) (hs : 0 < s)
    (v : Plane) (hv : ‖v‖ = 1) :
    Tendsto (fun R => ω.response A R s v) atTop (𝓝 (ω.optical A s v)) :=
  (state_optical ω hs hv).1

end Spin

end Holsm
