module

public import Holsm.Atomic
public import Holsm.Canonical
public import Holsm.Stencil
public import Holsm.Selector

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open Module

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}

def step : Fin 3 → Site := ![0,e₁,e₂]
def Period.z (p : Period) := p.q ∘ step

lemma step_short (k : Fin 3) : ‖xy (step k)‖ ≤ 1 := by
  fin_cases k <;> simp [step]

def density (A : Model σ ι) (p : Period) :=
  weave p.z (barycentric A.ρ) (atom A p)

lemma dimension (σ I : Type) [Fintype σ] [Fintype I] [DecidableEq I] :
    finrank ℂ (Spins σ I) = Fintype.card σ ^ Fintype.card I := by
  unfold Spins
  rw [finrank_euclideanSpace,Fintype.card_fun]

namespace Room

variable (a : Room A p J)

include a in
lemma stencil : Stencil p.d A.ρ p.z (barycentric A.ρ) (3*J) := by
  have h := a.grid
  have hA := a.size.atoms
  have hr := a.size.offset
  let ρ := A.ρ
  have hx : p.d (p.q e₁) = axis := by
    rw [Period.d,disp,a.space.unique p.shortest (by simp;linarith [h.one]),xy_e₁]
  have he : p.d (p.q e₂) = north := by
    rw [Period.d,disp,a.space.unique p.shortest (by simp;linarith [h.one]),xy_e₂]
  have hz : p.z = ![0,p.q e₁,p.q e₂] := by
    funext k
    fin_cases k <;> simp [Period.z,step]
  rw [hz]
  have hj := h.one
  have hl : J ≤ 3*J := by linarith
  refine ⟨by linarith,hA.trans hl,by simp; linarith,fun a => (hr a).trans hl,?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [hx,he,h.zero] <;> linarith
  · intro a k
    have h₁ : |(ρ a).1| ≤ J := (show |(ρ a).1| ≤ ‖ρ a‖ by simp [Prod.norm_def]).trans (hr _)
    have h₂ : |(ρ a).2| ≤ J := (show |(ρ a).2| ≤ ‖ρ a‖ by simp [Prod.norm_def]).trans (hr _)
    fin_cases k <;> simp [barycentric] <;> try linarith
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  · intro a
    simp [Fin.sum_univ_three,barycentric]
    ring
  · intro a
    ext <;> simp [Fin.sum_univ_three,barycentric,h.zero,hx,he,axis,north]

include a in
lemma total : totalQ (density A p) = ∑ i, totalQ (atom A p i) := a.stencil.total _

lemma micro : Micro p.d a.term (density A p) (more (3*J)) :=
  (a.orbitals.increase (show 2*J ≤ 3*J by linarith [a.size.one])).weave_micro a.stencil

lemma self : IsSelfAdjoint (bulk a.term) := a.micro.bulk_star

lemma norm : ‖bulk a.term‖ ≤ vol p.G*J :=
  (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a.bound i).trans_eq
    (by rw [nsmul_eq_mul]; rfl))

variable [Nonempty σ]

lemma index (a : Room A p J) : ∃ i, ∀ j, ev a.self i ≤ ev a.self j := by
  have hd : 0 < finrank ℂ (Spins σ p.G) := by
    rw [dimension]
    exact pow_pos Fintype.card_pos _
  have : Nonempty (Idx (Spins σ p.G)) := ⟨⟨0,hd⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (ev a.self) Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

def bottom (a : Room A p J) := ev a.self a.index.choose

lemma bottom_bound : |a.bottom| ≤ vol p.G*J := (ev_abs a.self _).trans a.norm

lemma nonneg : PositiveH (bulk a.term - (a.bottom:ℂ) • 1) := by
  refine ⟨by change star _ = _; simp [a.micro.bulk_star],fun x => ?_⟩
  have he : bulk a.term - (a.bottom:ℂ) • 1 =
      diag a.self (fun e => (e:ℂ)-a.bottom) := by rw [diag_sub,diag_self,diag_const]
  rw [he,diag_energy,spect]
  apply Finset.sum_nonneg
  intro i _
  simp only [Complex.sub_re,Complex.ofReal_re]
  exact mul_nonneg (sub_nonneg.mpr (a.index.choose_spec i)) (sq_nonneg _)

lemma attain : ∃ v : Spins σ p.G, ‖v‖ = 1 ∧ (bulk a.term - (a.bottom:ℂ) • 1) v = 0 :=
  ⟨basisH a.self a.index.choose,(basisH a.self).orthonormal.norm_eq_one _,
    by rw [sub_apply,apply_basis a.self,smul_apply,
      one_apply_eq_self]; exact sub_self _⟩

end Room

end Spin

end Holsm
