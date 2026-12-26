module

public import Holsm.Filtered
public import Holsm.Commutators
public import Holsm.Descent
public import Holsm.Waves

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {s : Source} {J C r : ℝ} {f g : ℝ → ℂ}
variable {p q : AddChar s.G ℂ} {u v : Plane}

def lineMode (m : Realized s J) (r : ℝ) (f : ℝ → ℂ) (p : AddChar s.G ℂ) :=
  four p (LocalOp m r f)

def spatial (m : Realized s J) (r : ℝ) (f g : ℝ → ℂ) (p : AddChar s.G ℂ) :=
  meanBracket p (LocalOp m r f) (LocalOp m r g)

lemma lineMode_eq (m : Realized s J) (r : ℝ) (f : ℝ → ℂ) (p : AddChar s.G ℂ) :
    lineMode m r f p = mult m.pos.1 f r (four p s.probe) := by
  rw [← mult_apply,four_map]; rfl

lemma spatial_signed (m : Realized s J) (r : ℝ) (F : ℝ → ℝ) (p : AddChar s.G ℂ) :
    signed m.pos.1 F r (four p s.probe) =
      (r:ℂ) • spatial m r (fun _ => 1) (fun z => (F z:ℂ)) p := by
  simp only [spatial,meanBracket,LocalOp.one,signed]
  rw [← lineMode_eq m]; rfl

lemma spatial_forward (m : Realized s J) (r : ℝ) (g : ℝ → ℂ) (p : AddChar s.G ℂ) :
    forward m.pos.1 g r (four p s.probe) = spatial m r g g p := by
  rw [forward,← lineMode_eq]; rfl

lemma LocalOp.star_pair (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : fastTime f C) (hg : fastTime g C) (x y : s.G) :
    ‖bracket (star (LocalOp m r f x)) (LocalOp m r g y)‖ ≤
      localCost J C r * tail 1 (sep s.d x y)^2 := by
  rw [LocalOp.star_eq]; exact LocalOp.pair m hr.1 hr.2 hf.flip hg x y

lemma LocalOp.row (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : fastTime f C) :
    rowBound (LocalOp m r f) (localCost J C r*(98*J)) := by
  intro x
  have hp := local_cost_pos m.micro.grid.jpos hf.1 hr.1
  have he (y) : ‖bracket (LocalOp m r f x) (star (LocalOp m r f y))‖ ≤
      localCost J C r * tail 1 (sep s.d x y) := by
    rw [LocalOp.star_eq]
    refine (LocalOp.pair m hr.1 hr.2 hf hf.flip x y).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (tail_pos zero_lt_one (sep_nn ..)).le
        (tail_le_one zero_lt_one (sep_nn ..)) (by decide)) hp.le
  refine (Finset.sum_le_sum (fun y _ => he y)).trans ?_
  rw [← Finset.mul_sum]
  simpa using mul_le_mul_of_nonneg_left (sum_tail m.micro.grid x zero_lt_one le_rfl) hp.le

lemma spatial_norm (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : fastTime f C) (hg : fastTime g C) (p : AddChar s.G ℂ) :
    ‖spatial m r f g p‖ ≤ localCost J C r*(98*J) := by
  have hp := local_cost_pos m.micro.grid.jpos hf.1 hr.1
  exact average_norm m.micro.grid p hp.le fun i j => (LocalOp.star_pair m hr hf hg i j).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one (tail_pos zero_lt_one (sep_nn ..)).le
      (tail_le_one zero_lt_one (sep_nn ..)) (by decide)) hp.le)

lemma spatial_local (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : fastTime f C) (hg : fastTime g C) {w : ℝ → ℂ} (hw : fastTime w C)
    (p : AddChar s.G ℂ) (k : s.G) :
    ‖bracket (spatial m r f g p) (LocalOp m r w k)‖ ≤
      triple (localCost J C r) J / vol s.G :=
  average_local m.micro.grid p k (local_cost_pos m.micro.grid.jpos hf.1 hr.1).le
    (LocalOp.bound m hr.1 hf) (LocalOp.bound m hr.1 hg) (LocalOp.bound m hr.1 hw k)
    (LocalOp.star_pair m hr hf hg) (fun i => LocalOp.star_pair m hr hf hw i k)
    (fun i => LocalOp.pair m hr.1 hr.2 hg hw i k)

lemma spatial_mode (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : fastTime f C) (hg : fastTime g C) {w : ℝ → ℂ} (hw : fastTime w C)
    (p q : AddChar s.G ℂ) :
    ‖bracket (spatial m r f g p) (lineMode m r w q)‖ ≤
      triple (localCost J C r) J / side s.G :=
  average_mode q (spatial_local m hr hf hg hw p)

lemma spatial_pair (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : fastTime f C) (hg : fastTime g C) {u w : ℝ → ℂ} (hu : fastTime u C)
    (hw : fastTime w C) (p q : AddChar s.G ℂ) :
    ‖bracket (spatial m r f g p) (spatial m r u w q)‖ ≤
      quad (localCost J C r) J / side s.G := by
  apply average_double m.micro.grid p (local_cost_pos m.micro.grid.jpos hf.1 hr.1).le
    (LocalOp.bound m hr.1 hf) (LocalOp.bound m hr.1 hg) (spatial_norm m hr hu hw q)
    (LocalOp.star_pair m hr hf hg) _ (spatial_local m hr hu hw hg q)
  intro i
  rw [LocalOp.star_eq]
  exact spatial_local m hr hu hw hf.flip q i

lemma matchesAt.close (hp : matchesAt s.d p u) (hq : matchesAt s.d q v) (x : s.G) :
    ‖p x - q x‖ ≤ 2*‖u-v‖*‖s.d x‖ := by
  rw [hp x,hq x]
  refine (phase_lip ..).trans ?_
  have he : pairing u (s.d x) - pairing v (s.d x) = pairing (u-v) (s.d x) := by
    simp only [pairing,Prod.fst_sub,Prod.snd_sub]; ring
  rw [he]; exact pair_le ..

lemma spatial_lip (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hf : fastTime f C) (hg : fastTime g C)
    (hp : matchesAt s.d p u) (hq : matchesAt s.d q v) :
    ‖spatial m r f g p - spatial m r f g q‖ ≤
      (2*localCost J C r*(98*J))*‖u-v‖ := by
  simp only [spatial,meanBracket,four_bracket,← smul_sub,← Finset.sum_sub_distrib,← sub_smul]
  apply cost_matrix
  intro i
  have hd := local_cost_pos m.micro.grid.jpos hf.1 hr.1
  let D := localCost J C r
  have hh (j : s.G) : sep s.d i j * tail 1 (sep s.d i j) ≤ 1 := by
    let d := sep s.d i j
    have hn : 0 ≤ d := sep_nn ..
    change d * (1 / (1+1*d)^4) ≤ 1
    rw [one_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
      (le_add_of_nonneg_right hn) (by decide))
  refine le_trans (b:=(∑ j, (2*D*‖u-v‖)*tail 1 (sep s.d i j))) ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul]
    have hh0 := mul_le_mul (matchesAt.close (s:=s) hp hq (i-j))
      (LocalOp.star_pair m hr hf hg i j) (norm_nonneg _) (by positivity)
    exact hh0.trans (by
      have hn := tail_pos zero_lt_one (sep_nn s.d i j)
      unfold D
      simp only [sep] at hh hn ⊢
      linarith only [mul_le_mul_of_nonneg_left (hh j) (show 0 ≤ 2*localCost J C r*‖u-v‖*tail 1 ‖s.d (i-j)‖ by positivity)])
  · rw [← Finset.mul_sum]
    have hs : ∑ j, tail 1 (sep s.d i j) ≤ 98*J :=
      by simpa using sum_tail m.micro.grid i zero_lt_one le_rfl
    unfold D
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

end Holsm
