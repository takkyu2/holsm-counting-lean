module

public import Holsm.StateSpace
public import Holsm.SpinShell
public import Holsm.SpinLimit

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

namespace Invariant

def metallic (ω : Invariant σ) (A : Model σ ι) : Prop :=
  ∃ L : ℝ → Plane → ℝ, BM4 L ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ v : Plane, v = axis ∨ v = north →
      Tendsto (fun R => ω.response A R s v) atTop (𝓝 (L s v))

end Invariant

variable [Nonempty σ]

lemma Invariant.min_rep (h : ω.minimum A) : ω.representation.minimum A := by
  intro ν
  rw [ω.recovers_all]
  exact h ν

lemma Invariant.resp_rep (ω : Invariant σ) (A : Model σ ι) (R s : ℝ) (v : Plane) :
    ω.representation.uniform A R s v = ω.response A R s v := by
  rw [Representation.uniform,Representation.read,energy,ω.recovers_all]
  rfl

lemma Invariant.bm_rep (h : ω.metallic A) : ω.representation.metallic A := by
  unfold Representation.metallic
  simp only [ω.resp_rep]
  exact h

lemma Invariant.limit_rep {b : ℕ → Reference A} (h : ω.localLimit b) :
    Spin.localLimit b ω.representation := by
  unfold Spin.localLimit
  simp only [ω.recovers_all]
  exact h

end Spin

end Holsm
