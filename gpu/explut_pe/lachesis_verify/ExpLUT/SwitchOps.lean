import ExpLUT.SwitchALU

/-! A schedule certificate for one production tower. The dependency
check tracks mathematical wires at register numbers. Loads, local
stores and pointer updates remain part of the generated code. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace Switch


inductive Input where
  | q
  | source (i : Nat)
  | weight (j : Nat)
  | pre (j : Nat)
  | shuffled (i : Nat)
deriving DecidableEq

def Input.value (t : Tower) : Input → Nat
  | .q => t.q
  | .source i => t.x i
  | .weight j => t.weight j
  | .pre j => t.pre j
  | .shuffled i => t.permute i

def Input.space : Input → Win
  | .shuffled _ => .sp .local
  | _ => .sp .global

def Input.base : Input → Nat
  | .q => 187
  | .source _ => 184
  | .weight j | .pre j => if j = 32 then 186 else 15
  | .shuffled i => 31+10*i

def Input.off (L : Nat) : Input → Int
  | .q | .shuffled _ => 0
  | .source i => 8*i-64
  | .weight j => if j = 32 then 1040*L else 16*(L+j)
  | .pre j => if j = 32 then 1040*L+8 else 16*(L+j)+8

inductive Wire where
  | field (v : Input)
  | level (inv : Bool) (s i : Nat)
  | scaled (i : Nat)
  | output (i : Nat)
  | next
deriving DecidableEq

def Wire.value (ptr : Nat → Nat) (t : Tower) : Wire → Nat
  | .field f => f.value t
  | .level inv s i => t.level inv s i
  | .scaled i => t.scaled i
  | .output i => t.aut i
  | .next => add (ptr 15) 512

def Input.wire : Input → Wire
  | .shuffled i => .level true 0 i
  | v => .field v

inductive Point where
  | twist | norm | finish
deriving DecidableEq

def Point.input (i : Nat) : Point → Wire
  | .twist => .field (.source i)
  | .norm => .level true 4 i
  | .finish => .scaled i

def Point.output (i : Nat) : Point → Wire
  | .twist => .level false 0 i
  | .norm => .scaled i
  | .finish => .output i

def Point.factor (i : Nat) : Point → Nat
  | .twist => i
  | .norm => 32
  | .finish => (32-i)%32

inductive Gate where
  | fetch (v : Input)
  | point (p : Point) (i x w : Nat)
  | pair (inv : Bool) (s i x y w : Nat)
  | stash (i x y : Nat)
  | save (i x : Nat)
  | advance
deriving DecidableEq

def Gate.count : Gate → Nat
  | .fetch _ | .advance => 1
  | .point .. => 7
  | .pair .. => 16
  | .stash .. | .save .. => 0

def Gate.body (L d : Nat) : Gate → Code
  | .fetch f => [(none,.ld .weak f.space 8 [d] (.disp f.base 64 (f.off L)))]
  | .point _ _ x w => mulCode d x w (w+1) 204
  | .pair true _ _ x y w => revCode d x y w (w+1) 204
  | .pair false s _ x y w =>
    if s = 3 then flushCode d x y w (w+1) 204 else fwdCode d x y w (w+1) 204
  | .stash i x y => [(none,.st .weak (.sp .local) 8 (.disp 188 64 (8*i)) [.reg x,.reg y])]
  | .save i x => [(none,.st .weak (.sp .local) 8 (.disp 8 64 (8*i)) [.reg x])]
  | .advance => [(none,.alu (.add 64) d [.reg 15,.imm 512])]

def Gate.events (L : Nat) (ptr : Nat → Nat) (t : Tower) : Gate → List Access
  | .fetch f => [.read f.space 8 (address (ptr f.base) (f.off L)) (f.value t)]
  | .stash i _ _ => [.localPair 8 (address (ptr 188) (8*i)) (t.forward i) (t.forward (i+1))]
  | .save i _ => [.localWord (address (ptr 8) (8*i)) (t.aut i)]
  | _ => []

abbrev Book := List (Nat × Wire)

def coefficients (w j : Nat) : Book :=
  [(204,.field .q),(w,.field (.weight j)),(w+1,.field (.pre j))]

def Gate.needs : Gate → Book
  | .fetch _ | .advance => []
  | .point p i x w => (x,p.input i) :: coefficients w (p.factor i)
  | .pair inv s i x y w =>
    (x,.level inv s i) :: (y,.level inv s (i+width inv s)) :: coefficients w (exponent inv s i)
  | .stash i x y => [(x,.level false 4 i),(y,.level false 4 (i+1))]
  | .save i x => [(x,.output i)]

def Gate.writes (d : Nat) : Gate → Book
  | .fetch f => [(d,f.wire)]
  | .point p i _ _ => [(d+6,p.output i)]
  | .pair inv s i _ _ _ =>
    [(d+(if inv || s == 3 then 15 else 8),.level inv (s+1) i),
     (d+(if inv then 11 else if s = 3 then 14 else 15),.level inv (s+1) (i+width inv s))]
  | .advance => [(d,.next)]
  | _ => []

def Gate.valid : Gate → Bool
  | .fetch (.shuffled i) => i < 16
  | .point _ i _ _ => i < 16
  | .pair inv s i _ _ _ => i%(2*width inv s) < width inv s
  | _ => true

def Known (ptr : Nat → Nat) (t : Tower) (s : S) (b : Book) :=
  ∀ z ∈ b, s.regs z.1 = some (z.2.value ptr t)

def pointer (r : Nat) :=
  r = 8 ∨ r = 15 ∨ r = 184 ∨ r = 186 ∨ r = 187 ∨ r = 188 ∨ ∃ i < 16, r = 31+10*i

def Pointers (ptr : Nat → Nat) (s : S) :=
  ∀ r, pointer r → s.regs r = some (ptr r)

def Before (d : Nat) (bk : Book) := ∀ z ∈ bk, z.1 < d

private theorem pointerSmall {r : Nat} (p : pointer r) : r < 189 := by
  unfold pointer at p
  rcases p with h|h|h|h|h|h|⟨i,hi,h⟩ <;> omega

private theorem fetchPtr {f : Input} (h : (Gate.fetch f).valid) : pointer f.base := by
  cases f <;> simp [Input.base,pointer] at *
  all_goals (simp [Gate.valid] at h; grind)

private theorem outputEq {t : Tower} (good : t.Good) (p : Point) {i : Nat} (hi : i < 16)
    (ptr : Nat → Nat) :
    shoup ((p.input i).value ptr t) (t.weight (p.factor i)) (t.pre (p.factor i)) t.q =
      (p.output i).value ptr t := by
  have positive := good.1
  have bound := good.2.1
  have factors := (switch_bounds good).1
  have small : (p.input i).value ptr t < t.q := by
    cases p with
    | twist => exact good.2.2.2.2 i hi
    | norm => exact (switch_bounds good).2.1 true 4 i
    | finish => exact ((switch_bounds good).2.2 i).1
  rw [Tower.pre,shoup_eq small (factors _).1 bound]
  cases p
  · rfl
  · rfl
  · change t.scaled i * t.weight _ % t.q = t.aut i
    rfl

private theorem gateCert {s : S} {t : Tower} {ptr : Nat → Nat} {d L : Nat} {g : Gate}
    (good : t.Good) (bases : Pointers ptr s) (ok : g.valid)
    (haveRegs : Known ptr t s g.needs) (below : Before d g.needs) :
    Gives s d (g.body L d) (g.events L ptr t) (fun u => Known ptr t u (g.writes d)) := by
  intro e cut tail rest cont
  cases g with
  | fetch f =>
    have read := bases _ (fetchPtr ok)
    refine Cert.load ?_ (cont _ rfl ?_ ?_)
    · simp [TState.val,read,address]
    · intro r hr
      simp [TState.adv,TState.set,show r ≠ d by omega]
    · intro z hz
      rw [List.mem_singleton.mp hz]
      have same : f.wire.value ptr t = f.value t := by cases f <;> rfl
      simp [TState.adv,TState.set,same]
  | advance =>
    have read := bases 15 (by simp [pointer])
    refine Cert.alu [ptr 15,512] ?_ rfl rfl (cont _ rfl ?_ ?_)
    · simp [TState.val,read]
    · intro r hr
      simp [TState.adv,TState.set,show r ≠ d by omega]
    · intro z hz
      rw [List.mem_singleton.mp hz]
      simp [TState.adv,TState.set,Wire.value,add]
  | point p i x w =>
    simp [Known,Before,Gate.needs,coefficients] at haveRegs below
    obtain ⟨hx,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,bq,bw,bu⟩ := below
    refine mulBlock bx bw bu bq hx hw hu hq ?_
    intro u pc keep value
    refine cont _ pc keep ?_
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact value.trans (congrArg some (outputEq good p (of_decide_eq_true ok) ptr))
  | pair inv n i x y w =>
    simp [Known,Before,Gate.needs,coefficients] at haveRegs below
    obtain ⟨hx,hy,hq,hw,hu⟩ := haveRegs
    obtain ⟨bx,by',bq,bw,bu⟩ := below
    have eq := switch_butterfly good inv n i (of_decide_eq_true ok)
    cases inv
    · by_cases last : n = 3
      · subst n
        refine flushBlock bx by' bw bu bq hx hy hw hu hq ?_
        intro u pc keep value
        refine cont _ pc keep ?_
        simp [Known,Gate.writes]
        exact ⟨value.1.trans (congrArg some (congrArg Prod.fst eq)),
          value.2.trans (congrArg some (congrArg Prod.snd eq))⟩
      · simp only [Gate.body,ite_eq_right last,Gate.events,List.nil_append] at cont ⊢
        refine fwdBlock bx by' bw bu bq hx hy hw hu hq ?_
        intro u pc keep value
        refine cont _ pc keep ?_
        simp [Known,Gate.writes,last]
        exact ⟨value.1.trans (congrArg some (congrArg Prod.fst eq)),
          value.2.trans (congrArg some (congrArg Prod.snd eq))⟩
    · refine revBlock bx by' bw bu bq hx hy hw hu hq ?_
      intro u pc keep value
      refine cont _ pc keep ?_
      simp [Known,Gate.writes]
      exact ⟨value.1.trans (congrArg some (congrArg Prod.fst eq)),
        value.2.trans (congrArg some (congrArg Prod.snd eq))⟩
  | stash i x y =>
    have read := bases 188 (by simp [pointer])
    simp [Known,Gate.needs] at haveRegs
    have small (j : Nat) : t.forward j % 2^(8*8) = t.forward j :=
      Nat.mod_eq_of_lt (Nat.lt_trans ((switch_bounds good).2.1 false 4 j)
        (show t.q < B by have := good.2.1; omega))
    have hx : s.regs x = some (t.forward i) := haveRegs.1
    have hy : s.regs y = some (t.forward (i+1)) := haveRegs.2
    simp only [Gate.events,List.cons_append,List.nil_append]
    rw [← small i,← small (i+1)]
    refine Cert.localPair _ _ ?_ ?_ ?_ (cont _ rfl (fun _ _ => rfl) ?_)
    · simp [TState.val,read,address]
    · exact hx
    · exact hy
    · simp [Known,Gate.writes]
  | save i x =>
    have read := bases 8 (by simp [pointer])
    simp [Known,Gate.needs] at haveRegs
    have small : t.aut i % B = t.aut i :=
      Nat.mod_eq_of_lt (Nat.lt_trans ((switch_bounds good).2.2 i).2
        (by have := good.2.1; omega))
    simp only [Gate.events,List.cons_append,List.nil_append]
    rw [← small]
    refine Cert.localWord _ ?_ haveRegs (cont _ rfl (fun _ _ => rfl) ?_)
    · simp [TState.val,read,address]
    · simp [Known,Gate.writes]

def body (L : Nat) : Nat → List Gate → Code
  | _, [] => []
  | d, g::gs => g.body L d ++ body L (d+g.count) gs

def events (L : Nat) (ptr : Nat → Nat) (t : Tower) (gs : List Gate) :=
  gs.flatMap (Gate.events L ptr t)

def validate (target : Nat) : Nat → Book → List Gate → Bool
  | _, bk, [] => decide ((target,Wire.next) ∈ bk)
  | d, bk, g::gs =>
    g.valid && g.needs.all (fun z => decide (z ∈ bk)) &&
    (g.writes d).all (fun z => decide (z.1 < d+g.count)) &&
    validate target (d+g.count) (g.writes d ++ bk) gs

private theorem chain {s : S} {ptr : Nat → Nat} {t : Tower} {L d target : Nat} {gs : List Gate}
    {bk : Book} (good : t.Good) (bases : Pointers ptr s) (low : 189 ≤ d)
    (known : Known ptr t s bk) (bound : Before d bk)
    (ok : validate target d bk gs = true) :
    Gives s 189 (body L d gs) (events L ptr t gs)
      (fun u => u.regs target = some (add (ptr 15) 512)) := by
  induction gs generalizing s d bk with
  | nil =>
    intro e cut tail rest cont
    exact cont s rfl (fun _ _ => rfl) (known (target,.next) (of_decide_eq_true ok))
  | cons g gs ih =>
    simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨valid,needs⟩,writes⟩,ok⟩ := ok
    intro e cut tail rest cont
    rw [body,List.append_assoc,events,List.flatMap_cons,List.append_assoc]
    refine gateCert good bases valid (fun z hz => known z (needs z hz))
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
    have ptr' : Pointers ptr u := fun i hi =>
      (keep _ (lt_of_lt_of_le (pointerSmall hi) low)).trans (bases i hi)
    refine ih ptr' (by omega) next nextB ok ?_
    intro v pc' keep' final
    refine cont _ ?_ (fun i hi => (keep' i hi).trans (keep i (by omega))) final
    rw [body,List.length_append,pc',pc,Nat.add_assoc]

end Switch
open Switch

theorem switch_chain {s : S} {ptr : Nat → Nat} {t : Tower} {L target : Nat} {gs : List Gate}
    (good : t.Good) (bases : Pointers ptr s) (ok : validate target 189 [] gs) :
    Gives s 189 (body L 189 gs) (events L ptr t gs)
      (fun u => u.regs target = some (add (ptr 15) 512)) :=
  chain good bases le_rfl (by simp [Known]) (by simp [Before]) ok

#print axioms switch_chain
end ExpLUT
