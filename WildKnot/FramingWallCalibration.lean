module

public import WildKnot.TubeLiftPatternWallData
public import WildKnot.PathBarQuotient
public import WildKnot.ClaspCoordinates

@[expose] public section

/-!
# Angular calibration of the wall labels

Only the meridional seam contributes to the second exponent sum. On
crossing it to the left, the representative X increases by one period
relative to the local displacement. The quotient of labels records that
integer exactly.
-/

namespace WildKnot.Clasp.Wall

open Topology Filter Fox
noncomputable section

private theorem exponent_branch (P : Prop) [Decidable P] (g : Link) :
    Link.exponent true (if P then g else 1) = if P then Link.exponent true g else 0 := by
  split <;> simp

theorem horizontal_exponent (x y z : ℝ) (b : Bool) :
    Link.exponent true (jumps horizontal x y z b) = 0 := by
  simp only [jumps,horizontal,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Link.exponent_mul,Step.jump,exponent_branch]
  norm_num [gen,count,countLetter]

theorem vertical_exponent (x y z : ℝ) (hy : -100 < y ∧ y < 100) (hz : z < 100) :
    Link.exponent true (jumps vertical y x z false) = if x = 0 then -1 else 0 := by
  simp only [jumps,vertical,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Link.exponent_mul,Step.jump,exponent_branch]
  norm_num [gen,count,countLetter,hy.1,hy.2.le,hz]

theorem gauge_exponent (p : Complement) (u v : ℝ) :
    Link.exponent true ((raw (X p) (Y p) (Z p)).gauge u v) =
      if u < 0 then 0 else if X p = 0 then -1 else 0 := by
  unfold Code.gauge
  split <;> split <;>
    simp [raw,horizontal_exponent,vertical_exponent _ _ _ (Y_bound p) (Z_bound p)]

theorem calibration (p : Complement) :
    ∀ᶠ q in 𝓝 p,
      ↑(Link.exponent true ((raw (X p) (Y p) (Z p)).gauge (delta p q).1 (delta p q).2) -
        Link.exponent true ((raw (X p) (Y p) (Z p)).gauge 0 0)) =
          (X q - X p - (delta p q).1) / 100 := by
  filter_upwards [X_near p] with q h
  rw [gauge_exponent,gauge_exponent,ite_eq_right (lt_irrefl (0:ℝ))]
  rcases h with he | ⟨hx,hd,_,he⟩
  · by_cases hx : X p = 0
    · have hd : ¬ (delta p q).1 < 0 := by linarith [(X_bound q).1]
      rw [ite_eq_right hd,sub_self,Int.cast_zero,he]
      ring
    · simp [hx,he]
  · rw [ite_eq_left hd,ite_eq_left hx,he,hx]
    norm_num

end
end WildKnot.Clasp.Wall
