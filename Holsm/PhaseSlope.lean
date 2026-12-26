module

public import Holsm.Uniform
public import Holsm.DualLift

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

def slopeCost (J : ℝ) := 1+6*J+16*J^2

omit [Fintype ι] in
lemma dipole_size (hg : Grid s.d J) (hp : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) :
    size s J (dipole s.d ρ v) (4*J) := by
  intro i k hk a
  have hd : ‖s.d (k-i)‖ ≤ J := (hg.sep_symm k i).le.trans hk
  rw [dipole,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  refine (pair_le ..).trans ?_
  rw [hv]
  linarith [norm_add_le (s.d (k-i)) (ρ a),hp a]

omit [Fintype ι] in
lemma shift_estimate (hg : Grid s.d J) (ha : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1)
    (ht : 0 < t) (ht' : 4*t*J ≤ 1) (hp : p ∈ mesh s.d (t • v) δ) (hδ : δ ≤ t^2) :
    size s J (shift s ρ (t • v) p - (t:ℂ) • dipole s.d ρ v) ((2*J+16*J^2)*t^2) := by
  intro i k hk a
  obtain ⟨u,hu,hu'⟩ := mesh_iff.mp hp
  let y := s.d (k-i)
  let q := t • v
  have hq : ‖q‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht.le,hv,mul_one]
  have hy : ‖y‖ ≤ J := (hg.sep_symm k i).le.trans hk
  have he : p (-(k-i)) = orbitPhase u y := by
    rw [AddChar.map_neg_eq_conj,hu,← phase_neg]
    simp [y,orbitPhase,phase]
  have hf : ‖orbitPhase u y - orbitPhase q y‖ ≤ 2*t^2*J := by
    have hf := phase_lip (-pairing u y) (-pairing q y)
    rw [neg_sub_neg,← neg_sub (pairing u _) (pairing q _),abs_neg,
      show pairing u y-pairing q y = pairing (u-q) y by
        simp only [pairing,Prod.fst_sub,Prod.snd_sub]; ring] at hf
    exact hf.trans ((pair_le ..).trans (by gcongr;exact hu'.trans hδ))
  have he' : orbitPhase q (y+ρ a) = orbitPhase q y * orbitPhase q (ρ a) := by
    rw [orbitPhase,orbitPhase,orbitPhase,← phase_sum]
    simp only [pairing,Prod.fst_add,Prod.snd_add];ring_nf
  have hb : ‖orbitPhase u y*orbitPhase q (ρ a)-orbitPhase q (y+ρ a)‖ ≤ 2*t^2*J := by
    rw [he',← sub_mul,norm_mul,show ‖orbitPhase q (ρ a)‖ = 1 from phase_norm _ _,mul_one]
    exact hf
  have hc := phase_remainder (q:=q) (y:=y+ρ a) (J:=2*J)
    (by rw [hq]; linarith) ((norm_add_le ..).trans (by linarith [ha a]))
  rw [hq] at hc
  have heq : ((-pairing q (y+ρ a):ℝ):ℂ)*Complex.I =
      (t:ℂ) * dipole s.d ρ v i k a := by
    simp only [q,y,pairing,dipole,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    push_cast; ring
  rw [heq] at hc
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,shift,he,sub_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (orbitPhase q (y+ρ a)) _).trans ?_
  exact (add_le_add hb hc).trans_eq (by ring)

omit [Fintype ι] in
lemma size.add {L R : ℝ} {f g : Coeff s.G ι} (hf : size s J f L) (hg : size s J g R) :
    size s J (f+g) (L+R) := by
  intro i k h a
  exact (norm_add_le ..).trans (add_le_add (hf i k h a) (hg i k h a))

omit [Fintype ι] in
lemma size.mono {L R : ℝ} (hf : size s J c L) (hl : L ≤ R) : size s J c R :=
  fun i k h a => (hf i k h a).trans hl

omit [Fintype ι] in
lemma size.fringe_bound (s : Source) (J : ℝ) (ι : Type) : size s J (fringe s J ι) 1 := by
  intro i k _ a
  unfold fringe
  split <;> simp

omit [Fintype ι] in
lemma expansion (hg : Grid s.d J) (ha : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (ht' : 4*t*J ≤ 1) (hp : p ∈ mesh s.d (t • v) δ)
    (hδ : δ ≤ t^2) :
    ∃ z : Coeff s.G ι, shift s ρ (t • v) p =
      (t:ℂ) • ((t:ℂ) • z + dipole s.d ρ v) ∧ size s J z (slopeCost J) := by
  let d := dipole s.d ρ v
  let f := shift s ρ (t • v) p
  let z := ((t:ℂ)^2)⁻¹ • (f - (t:ℂ) • d)
  have h₀ := ht.1
  have hj := hg.jpos
  refine ⟨z,?_,?_⟩
  · rw [smul_add,smul_smul,← sq]
    unfold z
    rw [smul_inv_smul₀ (by exact_mod_cast (pow_pos h₀ 2).ne'),sub_add_cancel]
  · have h := shift_estimate hg ha hv h₀ ht' hp hδ
    intro i k hk a
    simp only [z,Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg h₀.le]
    rw [inv_mul_le_iff₀ (pow_pos h₀ 2)]
    exact (h i k hk a).trans (by unfold slopeCost; nlinarith [mul_pos hj (pow_pos h₀ 2)])

end Ward

end Holsm
