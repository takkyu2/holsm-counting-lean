module

public import Holsm.LocalOptics
public import Holsm.Middle

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

open RayBound

/-- Choose the frequency ratio before the signed response is fixed. -/
def ratio (J : ℝ) := 2048 * J * width J
def loss (J : ℝ) := 1/(1024 * (ratio J)^2)
def unitMass (J : ℝ) := floorCoeff (ratio J)/(4*J)

lemma ratio_spec {J : ℝ} (hj : 1 ≤ J) :
    1 ≤ ratio J ∧ 0 < loss J ∧ loss J ≤ 1 ∧ 0 < unitMass J := by
  obtain ⟨_,_,_,hw,_⟩ := zoom_spec hj
  have hm : 1 ≤ ratio J := by
    unfold ratio
    nlinarith [one_le_mul_of_one_le_of_one_le hj hw]
  have hp : 0 < ratio J := by linarith
  have hj' : 0 < J := by linarith
  refine ⟨hm,?_,?_,?_⟩
  · unfold loss; positivity
  · unfold loss; rw [div_le_iff₀ (by positivity)]; nlinarith
  · unfold unitMass floorCoeff; positivity

structure Calibration (J K γ c ρ : ℝ) : Prop where
  one : 1 ≤ J
  big : 1 ≤ K
  pos : 0 < γ
  scale : γ ≤ 1 / ratio J
  disk : γ ≤ 1 / K
  lower : cost J * γ^2 ≤ 1/(2*J)
  mass : c = unitMass J * γ^2 / 32
  cube : 4*size J*K^3 * γ ≤ unitMass J / 32
  radius : 0 < ρ
  small : ρ ≤ γ
  move : 2*size J*K * ρ ≤ c

variable {J K γ c ρ r : ℝ} {S P : Response}

lemma size_pos (hj : 1 ≤ J) : 0 < size J := by
  have h := localSize_one hj
  have hp : 0 < localSize J := by linarith
  unfold size
  positivity

lemma calibrated (hj : 1 ≤ J) (hk : 1 ≤ K) : ∃ γ c ρ, Calibration J K γ c ρ := by
  obtain ⟨hm,_,_,hd⟩ := ratio_spec hj
  have hs := size_pos hj
  have hj' : 0 < J := by linarith
  have hk' : 0 < K := by linarith
  have hm' : 0 < ratio J := by linarith
  have hp : ∀ᶠ γ : ℝ in 𝓝[>] 0, cost J * γ^2 < 1/(2*J) := by
    have hh := (show Continuous (fun x : ℝ => cost J * x^2) by fun_prop).continuousAt (x:=0)
    exact (hh.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using (show 0 < 1/(2*J) by positivity)))
  have he : ∀ᶠ γ : ℝ in 𝓝[>] 0, cost J * γ^2 < 1/(2*J) ∧ γ ∈ Ioo 0 (1/ratio J) ∧
      γ ∈ Ioo 0 (1/K) ∧ γ ∈ Ioo 0 ((unitMass J/32)/(4*size J*K^3)) :=
    hp.and (Filter.Eventually.and (Ioo_mem_nhdsGT (by positivity))
      (Filter.Eventually.and (Ioo_mem_nhdsGT (by positivity)) (Ioo_mem_nhdsGT (by positivity))))
  obtain ⟨γ,hg,hg',hk₁,hk₂⟩ := he.exists
  let c := unitMass J * γ^2 / 32
  have hγ := hg'.1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨γ,c,min γ (c/(2*size J*K)),hj,hk,hγ,hg'.2.le,hk₁.2.le,hg.le,rfl,
    ?_,by positivity,min_le_left _ _,?_⟩
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hk₂.2.le
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

end Holsm
