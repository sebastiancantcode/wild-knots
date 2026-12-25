module

public import WildKnot.FramingWall
public import WildKnot.FoxGroup
public import WildKnot.TubeLiftPatternCompleteness

@[expose] public section

/-!
# Downward walls and a transverse cut in the solid torus

The x coordinate is shifted by half a turn, placing the seam at zero.
The first three horizontal pieces are copies of right-end segments,
to make the same rules valid just to the left of the seam.
Horizontal pieces are crossed upwards, vertical pieces to the right.
Thus in both cases the sign is the strip determinant of the oriented
strand followed by the crossing direction.
-/

namespace WildKnot.Clasp.Wall
open Pattern Fox Fox.Letter
noncomputable section

def gen (a : Arc) : Link := Link.word [pos a]

structure Step where
  fixed : ℝ
  lo : ℝ
  hi : ℝ
  ht : ℝ → ℝ
  value : Link

def Step.jump (s : Step) (x y z : ℝ) (after : Bool) : Link :=
  if y = s.fixed ∧ z < s.ht x ∧
      (if after then s.lo ≤ x ∧ x < s.hi else s.lo < x ∧ x ≤ s.hi)
    then s.value else 1

def jumps (l : List Step) (x y z : ℝ) (after : Bool) : Link :=
  (l.map fun s => s.jump x y z after).prod

def horizontal : List Step := [
  ⟨20,-30,0,fun _ => 0,(gen 3)⁻¹⟩,
  ⟨-10,-30,0,fun _ => -5,gen 4⟩,
  ⟨-20,-70,0,fun x => (x-20)/18,gen 0⟩,
  ⟨0,20,40,fun _ => 0,gen 1⟩,
  ⟨0,40,60,fun _ => 0,gen 2⟩,
  ⟨20,0,60,fun _ => 0,(gen 2)⁻¹⟩,
  ⟨20,70,100,fun _ => 0,(gen 3)⁻¹⟩,
  ⟨10,60,70,fun _ => -5,(gen 3)⁻¹⟩,
  ⟨10,50,60,fun _ => -5,(gen 4)⁻¹⟩,
  ⟨10,40,50,fun x => 45-x,(gen 4)⁻¹⟩,
  ⟨-10,40,70,fun x => (55-x)/3,gen 4⟩,
  ⟨-10,70,100,fun _ => -5,gen 4⟩,
  ⟨-10,0,20,fun _ => -5,gen 5⟩,
  ⟨-10,20,30,fun _ => -5,gen 0⟩,
  ⟨-20,30,100,fun x => (x-120)/18,gen 0⟩,
  ⟨-20,0,20,fun x => (x-20)/18,gen 1⟩]

def vertical : List Step := [
  ⟨0,-100,100,fun _ => 100,(gen 6)⁻¹⟩,
  ⟨20,-20,0,fun _ => 0,(gen 1)⁻¹⟩,
  ⟨60,0,20,fun _ => 0,(gen 2)⁻¹⟩,
  ⟨70,10,20,fun y => (y-20)/2,gen 3⟩,
  ⟨40,-10,10,fun _ => 5,gen 4⟩,
  ⟨30,-20,-10,fun _ => -5,gen 0⟩]

def raw (x y z : ℝ) : Code Link :=
  ⟨jumps horizontal x y z false,jumps horizontal x y z true,
    jumps vertical y x z false,jumps vertical y x z true⟩

end
end WildKnot.Clasp.Wall
