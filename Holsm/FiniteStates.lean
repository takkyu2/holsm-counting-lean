module

public import Holsm.StateNet
public import Holsm.Representation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open scoped ComplexOrder ENNReal

namespace Holsm

namespace Spin

variable {σ : Type} [Fintype σ] [DecidableEq σ]
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

open StateNet

namespace Invariant

variable (ω : Invariant σ)

lemma zero (f : I ↪ Site) : ω.value f 0 = 0 := by
  have h := ω.linear f 0 0 1
  simpa using h.symm

def linearValue (f : I ↪ Site) : Op (Spins σ I) →ₗ[ℂ] ℂ where
  toFun := ω.value f
  map_add' X Y := by simpa using ω.linear f X Y 1
  map_smul' c X := by simpa [ω.zero] using ω.linear f 0 X c

def state (f : I ↪ Site) : Op (Spins σ I) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (ω.linearValue f) fun X hx => by
    obtain ⟨Y,rfl⟩ := Net.square hx
    exact Complex.nonneg_iff.mpr ⟨(ω.pos f Y).2,(ω.pos f Y).1.symm⟩

abbrev LocalAlg (σ : Type) [Fintype σ] [DecidableEq σ] (s : Finset Site) :=
  Op (Spins σ ↥s)

def net : Net (LocalAlg σ) where
  f s := ω.state (inc s)
  one s := ω.unit (inc s)
  U := Ultrafilter.of atTop

omit [DecidableEq I] in
lemma covers (f : I ↪ Site) : ∀ᶠ s in (ω.net.U : Filter (Finset Site)), sites f ⊆ s :=
  (eventually_ge_atTop (sites f)).filter_mono (Ultrafilter.of_le atTop)

def pad (σ : Type) [Fintype σ] [DecidableEq σ] (f : I ↪ Site) (X : Op (Spins σ I))
    (s : Finset Site) : LocalAlg σ s :=
  if h : sites f ⊆ s then onSites σ (withinSites f h) X else 0

def extend (f : I ↪ Site) (X : Op (Spins σ I)) : StateNet.Product (LocalAlg σ) :=
  ⟨pad σ f X,memℓp_infty_iff.mpr ⟨‖X‖,by
    rintro _ ⟨s,rfl⟩
    dsimp only [pad]
    split
    · exact phi_norm _ _
    · rw [norm_zero]
      exact norm_nonneg _⟩⟩

lemma extended {f : I ↪ Site} {s : Finset Site} (h : sites f ⊆ s) (X : Op (Spins σ I)) :
    extend f X s = onSites σ (withinSites f h) X := by simp [extend,pad,h]

lemma recovers (f : I ↪ Site) (X : Op (Spins σ I)) : ω.net.eval (extend f X) = ω.value f X := by
  apply ω.net.eval_const
  filter_upwards [ω.covers f] with s h
  rw [extended h]
  exact ω.nest (withinSites f h) (inc s) X

end Invariant

end Spin

end Holsm
