module

public import Holsm.Dynamics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {A : Type*} [CStarAlgebra A] {X Y Z P Q : A} {t C : ℝ}

lemma bracket_flip (X Y : A) : ‖bracket X Y‖ = ‖bracket Y X‖ := norm_sub_rev _ _

lemma evo_sub (X Y Z : A) (t : ℝ) :
    evolve X (Y-Z) t = evolve X Y t - evolve X Z t := by
  simp [evolve,mul_sub,sub_mul]

lemma evo_neg (X Y : A) (t : ℝ) : evolve (-X) Y t = evolve X Y (-t) := by simp [evolve,neg_smul]

lemma evo_restore (X Y : A) (t : ℝ) : evolve X (evolve X Y t) (-t) = Y := by
  rw [evo_add,neg_add_cancel,evolve_zero]

lemma evo_mul (hp : star P = P) (X Y : A) (t : ℝ) :
    evolve (Complex.I • P) (X*Y) t =
      evolve (Complex.I • P) X t * evolve (Complex.I • P) Y t := by
  simp only [evo_rot hp,uconj_mul (rot_mem hp _)]

lemma evo_star (hp : star P = P) (X : A) (t : ℝ) :
    star (evolve (Complex.I • P) X t) = evolve (Complex.I • P) (star X) t := by
  simp only [evo_rot hp,star_mul,star_star,mul_assoc]

lemma evo_bracket (hp : star P = P) (X Y : A) (t : ℝ) :
    evolve (Complex.I • P) (bracket X Y) t =
      bracket (evolve (Complex.I • P) X t) (evolve (Complex.I • P) Y t) := by
  rw [bracket,bracket,evo_sub,evo_mul hp,evo_mul hp]

lemma switch_time (hp : star P = P) (X Y : A) (t : ℝ) :
    ‖bracket (evolve (Complex.I • P) X t) Y‖ =
      ‖bracket X (evolve (Complex.I • P) Y (-t))‖ := by
  rw [← evolve_isometry (iskew hp) (bracket _ Y) (-t),evo_bracket hp,evo_restore]

lemma sk_diff (hp : star P = -P) (X : A) (t : ℝ) :
    ‖evolve (-P) X t - X‖ = ‖evolve P X t - X‖ := by
  rw [← evolve_isometry hp _ t,evo_sub,evo_neg,evo_add,add_neg_cancel,evolve_zero,norm_sub_rev]

lemma change_generator_pos (hp : star P = -P) (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ‖bracket (Q-P) (evolve Q X s)‖ ≤ C) :
    ‖evolve P X t - evolve Q X t‖ ≤ C*t := by
  let g := fun s => evolve (-P) (evolve Q X s) s
  let d := fun s => evolve (-P) (bracket (Q-P) (evolve Q X s)) s
  have hd (s) : HasDerivAt g (d s) s := by
    apply moving_frame
    convert evolve_ode Q X s using 1
    unfold bracket; noncomm_ring
  have hc : Continuous d := by
    let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    unfold d evolve bracket; fun_prop
  have hn : star (-P) = -(-P) := by rw [star_neg,hp]
  have hh := step_bound hd hc ht (fun s hs => by
    change ‖evolve (-P) _ _‖ ≤ C
    rw [evolve_isometry hn]
    exact h s hs)
  rw [← evolve_isometry hn _ t,evo_sub,evo_cancel,norm_sub_rev]
  simpa only [g,evolve_zero] using hh

lemma change_generator (hp : star P = P)
    (h : ∀ s : ℝ, |s| ≤ |t| → ‖bracket (Q-P) (evolve (Complex.I • Q) X s)‖ ≤ C) :
    ‖evolve (Complex.I • P) X t - evolve (Complex.I • Q) X t‖ ≤ C * |t| := by
  have ht (s : ℝ) (hs : |s| ≤ |t|) :
      ‖bracket (Complex.I • Q - Complex.I • P) (evolve (Complex.I • Q) X s)‖ ≤ C := by
    simpa only [← smul_sub,bracket,smul_mul_assoc,mul_smul_comm,norm_smul,Complex.norm_I,one_mul]
      using (show ‖Complex.I • bracket (Q-P) (evolve (Complex.I • Q) X s)‖ ≤ C by
        rw [norm_smul,Complex.norm_I,one_mul]; exact h s hs)
  rcases le_total 0 t with he|he
  · rw [abs_of_nonneg he]
    exact change_generator_pos (iskew hp) he fun s hs =>
      ht s (by rw [abs_of_nonneg hs.1,abs_of_nonneg he]; exact hs.2)
  · have hn := iskew hp
    have hneg : star (-(Complex.I • P)) = -(-(Complex.I • P)) := by rw [star_neg,hn]
    have eq (U : A) : evolve U X t = evolve (-U) X (-t) := by rw [evo_neg,neg_neg]
    rw [abs_of_nonpos he,eq (Complex.I • P),eq (Complex.I • Q)]
    apply change_generator_pos hneg (neg_nonneg.mpr he)
    intro s hs
    have hu := ht (-s) (by rw [abs_neg,abs_of_nonneg hs.1,abs_of_nonpos he]; exact hs.2)
    rw [show -(Complex.I • Q) - -(Complex.I • P) = -(Complex.I • Q - Complex.I • P) by abel,evo_neg]
    rw [bracket,neg_mul,mul_neg,← neg_sub',norm_neg]
    exact hu

end Holsm
