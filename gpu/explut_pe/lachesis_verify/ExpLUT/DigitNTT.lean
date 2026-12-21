import ExpLUT.SwitchOps
import ExpLUT.SwitchCode
import ExpLUT.Digits

/-! Register dependency check for the complete forward transform in peDigits.
This instruction order uses the same DIF butterfly for all four levels. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace Digit
open Switch (Tower Wire Book Known Before Gives Input)
abbrev words := Switch.words
abbrev bytes := Switch.bytes
abbrev depot := Switch.depot
open Switch (unroll)

def copyReg (L : Nat) := if L = 4 then 206 else 212
def first (L : Nat) := copyReg L + words L + 5
def qreg (L : Nat) := first L + 15

inductive Node where
  | read (f : Input)
  | twist (i x w : Nat)
  | pair (s i x y w : Nat)
  | save (i x : Nat)
deriving DecidableEq

def base (L : Nat) : Input → Nat
  | .q => first L - 1
  | .source .. => 9
  | _ => 16

def disp (L : Nat) : Input → Int
  | .source i => 8*i
  | f => f.off L

def space : Input → Win
  | .source .. => .sp .local
  | _ => .sp .global

def Node.count : Node → Nat
  | .read .. => 1
  | .twist .. => 7
  | .pair .. => 16
  | .save .. => 0

def Node.body (L d : Nat) : Node → Code
  | .read f => [(none,.ld .weak (space f) 8 [d] (.disp (base L f) 64 (disp L f)))]
  | .twist _ x w => Switch.mulCode d x w (w+1) (qreg L)
  | .pair _ _ x y w => Switch.fwdCode d x y w (w+1) (qreg L)
  | .save i x => [(none,.st .weak (.sp .local) 8 (.disp 7 64 (8*i)) [.reg x])]

def Node.events (L : Nat) (ptr : Nat → Nat) (t : Tower) : Node → List Access
  | .read f => [.read (space f) 8 (address (ptr (base L f)) (disp L f)) (f.value t)]
  | .save i _ => [.localWord (address (ptr 7) (8*i)) (t.forward i)]
  | _ => []

def factors (L w z : Nat) : Book :=
  [(qreg L,.field .q),(w,.field (.weight z)),(w+1,.field (.pre z))]

def Node.needs (L : Nat) : Node → Book
  | .read _ => []
  | .twist i x w => (x,.field (.source i)) :: factors L w i
  | .pair s i x y w => (x,.level false s i) :: (y,.level false s (i+Switch.width false s)) ::
      factors L w (Switch.exponent false s i)
  | .save i x => [(x,.level false 4 i)]

def Node.writes (d : Nat) : Node → Book
  | .read f => [(d,.field f)]
  | .twist i _ _ => [(d+6,.level false 0 i)]
  | .pair s i _ _ _ => [(d+8,.level false (s+1) i),(d+15,.level false (s+1) (i+Switch.width false s))]
  | .save .. => []

def Node.valid : Node → Bool
  | .twist i .. => i < 16
  | .pair s i .. => i%(2*Switch.width false s) < Switch.width false s
  | _ => true

def Pointer (L r : Nat) := r = 7 ∨ r = 9 ∨ r = 16 ∨ r = first L-1
def Pointers (L : Nat) (ptr : Nat → Nat) (s : S) :=
  ∀ r, Pointer L r → s.regs r = some (ptr r)

private theorem one {s : S} {t : Tower} {ptr : Nat → Nat} {d L : Nat} {g : Node}
    (good : t.Good) (bases : Pointers L ptr s) (ok : g.valid)
    (haveRegs : Known ptr t s (g.needs L)) (below : Before d (g.needs L)) :
    Gives s d (g.body L d) (g.events L ptr t) (fun u => Known ptr t u (g.writes d)) := by
  intro e cut tail rest cont
  cases g with
  | read f =>
    have read := bases (base L f) (by cases f <;> simp [base,Pointer])
    refine Cert.load ?_ (cont _ rfl ?_ ?_)
    · simp [TState.val,read,address]
    · intro r hr
      simp [TState.adv,TState.set,show r ≠ d by omega]
    · intro z hz
      rw [List.mem_singleton.mp hz]
      simp [TState.adv,TState.set,Wire.value]
  | twist i x w =>
    simp [Known,Before,Node.needs,factors] at haveRegs below
    obtain ⟨hx,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,bq,bw,bu⟩ := below
    refine Switch.mulBlock bx bw bu bq hx hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    apply value.trans
    change some (shoup (t.x i) (t.weight i) (t.pre i) t.q) = some (t.twist i)
    rw [Tower.pre,shoup_eq (good.2.2.2.2 i (of_decide_eq_true ok))
      ((switch_bounds good).1 i).1 good.2.1]
    rfl
  | pair lev i x y w =>
    simp [Known,Before,Node.needs,factors] at haveRegs below
    obtain ⟨hx,hy,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,by',bq,bw,bu⟩ := below
    have eq := switch_butterfly good false lev i (of_decide_eq_true ok)
    refine Switch.fwdBlock bx by' bw bu bq hx hy hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    simp [Known,Node.writes]
    exact ⟨value.1.trans (congrArg some (congrArg Prod.fst eq)),
      value.2.trans (congrArg some (congrArg Prod.snd eq))⟩
  | save i x =>
    have read := bases 7 (by simp [Pointer])
    simp [Known,Node.needs] at haveRegs
    have small : t.forward i % B = t.forward i :=
      Nat.mod_eq_of_lt (Nat.lt_trans ((switch_bounds good).2.1 false 4 i)
        (by have := good.2.1; omega))
    simp only [Node.events,List.cons_append,List.nil_append]
    rw [← small]
    refine Cert.localWord _ ?_ haveRegs (cont _ rfl (fun _ _ => rfl) ?_)
    · simp [TState.val,read,address]
    · simp [Known,Node.writes]

def body (L : Nat) : Nat → List Node → Code
  | _, [] => []
  | d, g::gs => g.body L d ++ body L (d+g.count) gs

def events (L : Nat) (ptr : Nat → Nat) (t : Tower) (gs : List Node) :=
  gs.flatMap (Node.events L ptr t)

def validate (L : Nat) : Nat → Book → List Node → Bool
  | _, _, [] => true
  | d, bk, g::gs =>
    g.valid && (g.needs L).all (fun z => decide (z ∈ bk)) &&
    (g.writes d).all (fun z => decide (z.1 < d+g.count)) &&
    validate L (d+g.count) (g.writes d ++ bk) gs

private theorem chain {s : S} {ptr : Nat → Nat} {t : Tower} {L d : Nat} {gs : List Node}
    {bk : Book} (good : t.Good) (bases : Pointers L ptr s) (low : first L ≤ d)
    (known : Known ptr t s bk) (bound : Before d bk)
    (ok : validate L d bk gs = true) :
    Gives s (first L) (body L d gs) (events L ptr t gs) (fun _ => True) := by
  induction gs generalizing s d bk with
  | nil =>
    intro e cut tail rest cont
    exact cont s rfl (fun _ _ => rfl) trivial
  | cons g gs ih =>
    simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨valid,needs⟩,writes⟩,ok⟩ := ok
    intro e cut tail rest cont
    rw [body,List.append_assoc,events,List.flatMap_cons,List.append_assoc]
    refine one good bases valid (fun z hz => known z (needs z hz))
      (fun z hz => bound z (needs z hz)) ?_
    intro u pc keep vals
    have next : Known ptr t u (g.writes d ++ bk) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact vals z hz
      · rw [keep _ (bound z hz),known z hz]
    have nextB : Before (d+g.count) (g.writes d ++ bk) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact writes z hz
      · exact Nat.lt_add_right _ (bound z hz)
    have big : 17 ≤ first L := by unfold first copyReg; split <;> omega
    have ptr' : Pointers L ptr u := fun i hi =>
      (keep _ (by unfold Pointer at hi; omega)).trans (bases i hi)
    refine ih ptr' (by omega) next nextB ok ?_
    intro v pc' keep' final
    refine cont _ ?_ (fun i hi => (keep' i hi).trans (keep i (by omega))) final
    rw [body,List.length_append,pc',pc,Nat.add_assoc]

def Node.offset (d : Nat) : Node → Node
  | .read f => .read f
  | .twist i x w => .twist i (d+x) (d+w)
  | .pair s i x y w => .pair s i (d+x) (d+y) (d+w)
  | .save i x => .save i (d+x)

def nodes (L : Nat) := ([
  .read (.source 1),
  .read (.source 2),
  .read (.source 3),
  .read (.source 4),
  .read (.source 5),
  .read (.source 6),
  .read (.source 7),
  .read (.source 8),
  .read (.source 9),
  .read (.source 10),
  .read (.source 11),
  .read (.source 12),
  .read (.source 13),
  .read (.source 14),
  .read (.source 15),
  .read .q,
  .read (.weight 0),
  .read (.pre 0),
  .read (.source 0),
  .twist 0 18 16,
  .read (.weight 1),
  .read (.pre 1),
  .twist 1 0 26,
  .read (.weight 2),
  .read (.pre 2),
  .twist 2 1 35,
  .read (.weight 3),
  .read (.pre 3),
  .twist 3 2 44,
  .read (.weight 4),
  .read (.pre 4),
  .twist 4 3 53,
  .read (.weight 5),
  .read (.pre 5),
  .twist 5 4 62,
  .read (.weight 6),
  .read (.pre 6),
  .twist 6 5 71,
  .read (.weight 7),
  .read (.pre 7),
  .twist 7 6 80,
  .read (.weight 8),
  .read (.pre 8),
  .twist 8 7 89,
  .read (.weight 9),
  .read (.pre 9),
  .twist 9 8 98,
  .read (.weight 10),
  .read (.pre 10),
  .twist 10 9 107,
  .read (.weight 11),
  .read (.pre 11),
  .twist 11 10 116,
  .read (.weight 12),
  .read (.pre 12),
  .twist 12 11 125,
  .read (.weight 13),
  .read (.pre 13),
  .twist 13 12 134,
  .read (.weight 14),
  .read (.pre 14),
  .twist 14 13 143,
  .read (.weight 15),
  .read (.pre 15),
  .twist 15 14 152,
  .pair 0 0 25 97 16,
  .pair 0 1 34 106 35,
  .pair 0 2 43 115 53,
  .pair 0 3 52 124 71,
  .pair 0 4 61 133 89,
  .pair 0 5 70 142 107,
  .pair 0 6 79 151 125,
  .pair 0 7 88 160 143,
  .pair 1 0 169 233 16,
  .pair 1 1 185 249 53,
  .pair 1 2 201 265 89,
  .pair 1 3 217 281 125,
  .pair 1 8 176 240 16,
  .pair 1 9 192 256 53,
  .pair 1 10 208 272 89,
  .pair 1 11 224 288 125,
  .pair 2 0 297 329 16,
  .pair 2 1 313 345 89,
  .pair 2 4 304 336 16,
  .pair 2 5 320 352 89,
  .pair 2 8 361 393 16,
  .pair 2 9 377 409 89,
  .pair 2 12 368 400 16,
  .pair 2 13 384 416 89,
  .pair 3 0 425 441 16,
  .save 0 553,
  .save 1 560,
  .pair 3 2 432 448 16,
  .save 2 569,
  .save 3 576,
  .pair 3 4 457 473 16,
  .save 4 585,
  .save 5 592,
  .pair 3 6 464 480 16,
  .save 6 601,
  .save 7 608,
  .pair 3 8 489 505 16,
  .save 8 617,
  .save 9 624,
  .pair 3 10 496 512 16,
  .save 10 633,
  .save 11 640,
  .pair 3 12 521 537 16,
  .save 12 649,
  .save 13 656,
  .pair 3 14 528 544 16,
  .save 14 665,
  .save 15 672] : List Node).map (Node.offset (first L))

end Digit
open Digit

theorem digit_ntt {s : S} {ptr : Nat → Nat} {t : Switch.Tower} {L : Nat}
    (shape : L = 4 ∨ L = 7) (good : t.Good) (bases : Pointers L ptr s) :
    Switch.Gives s (Digit.first L) (body L (Digit.first L) (nodes L)) (events L ptr t (nodes L))
      (fun _ => True) := by
  apply chain (bk := []) good bases le_rfl (by simp [Switch.Known]) (by simp [Switch.Before])
  rcases shape with rfl|rfl <;> decide +kernel

#print axioms digit_ntt
end ExpLUT
