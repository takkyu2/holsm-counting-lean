module

public import Holsm.PackingSum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}

abbrev startsAt (p p' : Period) := ↥(starts p.q p.cut p'.cut)

def fit (p p' : Period) (k : startsAt p p') : p.G ↪ p'.G where
  toFun x := lay p.q p.cut p'.q p'.cut (k,x)
  inj' := fun _ _ e => congrArg Prod.snd (lay_inj p.nearest p'.nearest e)

lemma fit_place (k : startsAt p p') (x : p.G) :
    fit p p' k x = place p'.q p.cut (p'.q k.val) x := map_add p'.q _ _

lemma match_term (a : Room A p J) (b : Room A p' J) (f : p.G ↪ p'.G)
    (i : p.G) (h : ∀ u : ↥A.S, f (i+p.q u) = f i+p'.q u) :
    b.term (f i) = onSites σ f (a.term i) := by
  have he : (a.cluster i).trans f = b.cluster (f i) := Function.Embedding.ext h
  rw [Room.term,Room.term,onSites_nested,he]

lemma fit_term (a : Room A p J) (b : Room A p' J) (k : startsAt p p') (i : p.G)
    (hi : i ∉ cutSites p.cut J) : b.term (fit p p' k i) = onSites σ (fit p p' k) (a.term i) := by
  apply match_term
  intro u
  rw [fit_place,fit_place]
  exact uncut_place p.nearest hi (a.size.support u) _ _

lemma fit_copies (σ : Type) [Fintype σ] [DecidableEq σ] (p p' : Period) :
    Copies (fun k => onSites σ (fit p p' k)) := by
  intro i j hij X Y
  exact onSites_commute _ _ (fun _ _ h => hij (congrArg Prod.fst
    (lay_inj p.nearest p'.nearest h))) _ _

lemma cover_size (a : Regular A p J) (b : Regular A p' J) (hc : 206080*J^2 ≤ M) :
    vol ((startsAt p p' × ↥(cutSites p.cut J)) ⊕ ↥(omitted (lay p.q p.cut p'.q p'.cut))) ≤
      M*(vol (startsAt p p')*side p.G + side p.G*side p'.G) := by
  have h₁ : ((cutSites p.cut J).card:ℝ) ≤ M*side p.G :=
    (cut_size a.shape p.nearest a.size.pos.le).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg J]) (side_pos _).le)
  have h₂ : ((omitted (lay p.q p.cut p'.q p'.cut)).card:ℝ) ≤ M*side p.G*side p'.G := by
    rw [missing (lay_inj p.nearest p'.nearest)]
    unfold vol
    rw [Fintype.card_coe]
    exact (a.shape.area b.shape p.nearest p'.nearest).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (side_pos _).le) (side_pos _).le)
  simp only [vol,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Nat.cast_add,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (starts p.q p.cut p'.cut).card)]

variable [Nonempty σ]

/-- A packing by actual translated copies, with a difference term on each
cut center and one bare term on every uncovered site. -/
lemma Regular.cover (a : Regular A p J) (b : Regular A p' J) (hc : 206080*J^2 ≤ M) :
    Nonempty (Cover a.room.box b.room.box a.room.bottom b.room.bottom M) := by
  let t := lay p.q p.cut p'.q p'.cut
  have ht : Function.Injective t := lay_inj p.nearest p'.nearest
  let φ := fun k => onSites σ (fit p p' k)
  let g := fun k i => φ k (a.room.term i)
  let U := cutSites p.cut J
  have hh := a.size.one
  refine cover_of_copies φ (repairs U t b.room.term g) (fit_copies σ p p') ?_ ?_ ?_
    (cover_size a b hc) ?_
  · exact sub_nonneg.mp ((missing ht) ▸ Nat.cast_nonneg (α:=ℝ) (omitted t).card)
  · unfold vol startsAt
    rw [Fintype.card_coe]
    exact (a.shape.area b.shape p.nearest p'.nearest).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (side_pos _).le) (side_pos _).le)
  · have he : 2*J ≤ M := by nlinarith
    rintro (⟨k,i⟩|x)
    · exact (norm_sub_le ..).trans ((add_le_add (b.room.bound _)
        ((phi_norm (φ k) _).trans (a.room.bound i))).trans (by linarith))
    · exact (b.room.bound _).trans (by linarith)
  · rw [a.room.raw,b.room.raw]
    simp only [bulk,map_sum]
    exact repair_sum U ht b.room.term g (fit_term a.room b.room)

variable {P : ℕ → Period}

lemma tiled (a : ∀ i, Regular A (P i) J) (hl : Tendsto (fun i => side (P i).G) atTop atTop) :
    ∃ C : ℝ, Tiled (fun i => (a i).room.box) (fun i => (a i).room.bottom) C := by
  let C := max (206080*J^2) (Real.log (Fintype.card σ))
  have hc : 206080*J^2 ≤ C := le_max_left _ _
  have hh := (a 0).size.one
  have ht : J ≤ C := by nlinarith
  refine ⟨C,by linarith,hl,⟨Fintype.card σ,Fintype.card_pos,le_max_right _ _,?_⟩,?_,?_⟩
  · exact fun i => (dimension σ (P i).G).le
  · exact fun i => ⟨(a i).room.term,(a i).room.raw,fun j => ((a i).room.bound j).trans ht⟩
  · exact Eventually.of_forall fun i => Eventually.of_forall fun j => (a i).cover (a j) hc

end Spin

end Holsm
