import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileRepeat

/-! # Ownership of a pass, including the two groups of the shorter pass -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def own (b : Plan) (c s j : ℕ) (a : b.Lane) (l : Loc) :=
  ∃ g < b.n/2^j, g%b.m = a.val ∧ cells c s j g l

def needCells (b : Plan) (c s j : ℕ) (a : b.Lane) (l : Loc) :=
  tables b c l ∨ own b c s j a l

variable {a' : b.Lane} {l : Loc}

theorem groups_apart (v : cells i s j g l) (w : cells i s j k l) : g = k := by
  obtain ⟨x,hx,e⟩ := v
  obtain ⟨y,hy,f⟩ := w
  rw [← owner_slot hx s g,(SharedArray.sameCell e f).2,owner_slot hy]

theorem one_lane (x : own b i s j a l) (y : own b i s j a' l) : a = a' := by
  obtain ⟨g,_,hg,z⟩ := x
  obtain ⟨k,_,hk,w⟩ := y
  exact Fin.ext (hg.symm.trans ((congrArg (·%b.m) (groups_apart z w)).trans hk))

theorem cell_inside (h : Groups b.n s (2^j)) (hg : g < b.n/2^j)
    (x : cells i s j g l) : row b i l := by
  obtain ⟨k,hk,y⟩ := x
  exact ⟨_,h.inside hg hk,y⟩

theorem own_inside (h : Groups b.n s (2^j)) (x : own b i s j a l) : row b i l := by
  obtain ⟨g,hg,_,y⟩ := x
  exact cell_inside h hg y

theorem row_iff (h : b.Tiled κ) (hj : s+j ≤ b.n.log2) (l : Loc) :
    row b i l ↔ ∃ a : b.Lane, own b i s j a l := by
  have u := groups h.powers hj
  constructor
  · rintro ⟨p,hp,z⟩
    have pos : 0 < b.m := by have := h.m32; omega
    refine ⟨⟨_,Nat.mod_lt _ pos⟩,_,u.owner_lt hp,rfl,rankIn s (2^j) p,Nat.mod_lt _ u.pos,?_⟩
    rwa [slot_owner]
  · exact fun ⟨_,x⟩ => own_inside u x

theorem free (h : Groups b.n s (2^j)) (a a' : b.Lane) (l : Loc) (x : own b i s j a l)
    (y : needCells b i s j a' l ∨ own b i s j a' l) : a = a' := by
  rcases y with ((y|y)|y)
  · exact (disjoint (own_inside h x) y).elim
  · exact one_lane x y
  · exact one_lane x y

theorem two_owned (h : b.Tiled κ) (l : Loc) :
    cells i s 1 a.val l ∨ cells i s 1 (a.val+b.m) l ↔ own b i s 1 a l := by
  have e : b.n/2^1 = 2*b.m := twice h
  constructor
  · rintro (x|x)
    · exact ⟨a.val,by omega,Nat.mod_eq_of_lt a.isLt,x⟩
    · exact ⟨a.val+b.m,by omega,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt],x⟩
  · rintro ⟨g,hg,m,w⟩
    by_cases lt : g < b.m
    · rw [Nat.mod_eq_of_lt lt] at m
      exact .inl (m ▸ w)
    · have sub : g-b.m < b.m := by omega
      rw [show g = g-b.m+b.m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt sub] at m
      exact .inr ((show g = a.val+b.m by omega) ▸ w)

theorem four_owned (l : Loc) : cells i s 2 a.val l ↔ own b i s 2 a l := by
  have e : b.n/2^2 = b.m := threads b
  constructor
  · exact fun x => ⟨a.val,by rw [e]; exact a.isLt,Nat.mod_eq_of_lt a.isLt,x⟩
  · rintro ⟨g,hg,m,w⟩
    rw [Nat.mod_eq_of_lt (hg.trans_eq e)] at m
    exact m ▸ w

theorem pair (x : Round b κ r 1) (w : JobPass κ b d heap t.1 (gap b κ r) 1 v M N) :
    let s := gap b κ r
    Moves (b.fast κ heap) t (needCells b t.1 s 1 t.2) (own b t.1 s 1 t.2) M N
      (entered κ b d t r) (completed κ b d t r) := by
  let s := gap b κ r
  have em := x.h.exact
  have pos := x.h.m32
  have h₁ : t.2.val < b.n/2 := by omega
  have h₂ : t.2.val+b.m < b.n/2 := by omega
  have f := ((onePair (t:=t) w h₁).after (repeatPair x.h t)).read
    (S:=needCells b t.1 s 1 t.2) (fun l z => z.imp_right (fun a =>
      (two_owned (a:=t.2) x.h l).mp (.inl a)))
  have g := (onePair (t:=t) w h₂).after (stopPair x.h t)
  refine Moves.pureStart (startPair x t) ((f.append g ?_ ?_).cast (two_owned x.h))
  · exact fun l z => z.imp_right (fun a => (two_owned (a:=t.2) x.h l).mp (.inr a))
  · rintro l z (u|u)
    · exact disjoint (cell_inside (groups x.h.powers w.levels) h₁ z) u
    · have := groups_apart z u
      omega

theorem body (x : Round b κ r j) (w : JobPass κ b d heap t.1 (gap b κ r) j v M N) :
    let s := gap b κ r
    Moves (b.fast κ heap) t (needCells b t.1 s j t.2) (own b t.1 s j t.2) M N
      (entered κ b d t r) (completed κ b d t r) := by
  have eq := (bits_ok κ x.pos).1
  rw [x.width] at eq
  rcases eq with rfl|rfl
  · exact pair x w
  · refine ((quad (t:=t) x w).read (S:=needCells b t.1 (gap b κ r) 2 t.2) ?_).cast four_owned
    exact fun l z => z.imp_right (four_owned l).mp

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked
