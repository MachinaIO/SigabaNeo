import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveUnpack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Resolve

/-! # Decoding the returned Boolean at both call sites -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


open Choice (Path FiniteLane)
variable {r v w b f d k val pos : ℕ} {c : Test}

def whiteValue (accept : Bool) := point 2604 [(204,accept.toNat)]

theorem whiteReturn (u : Ready .white P t) (accept : Bool) :
    Preserves P t 204 blank blank M N (point 2592 [(2353,accept.toNat)]) (whiteValue accept) := by
  refine preserves (path:=.read (.block 2 []
        (.branch true (.block 9 [] .stop))) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases accept <;> exact path%[rfl,1,rfl,rfl,9,rfl,rfl,kept% 1]

structure WhiteOutput (accept : Bool) (s z : Thread) : Prop where
  value : Live z (whiteValue accept)
  kept : Kept 204 s z

theorem whiteCall (u : Ready .white P t) (h : (white d k b f).Valid) (hd : d < 2^64)
    (hr : r < 2^64) (hv : v < 2^64) (hw : w < 2^64) (M : Mem) :
    ∃ N, ∀ s, Live s (whiteSource d k b f val r v w) →
      FiniteLane P t (scratch .white t) M N s (WhiteOutput ((white d k b f).accept r v w) s)
        (scratch .white t) := by
  obtain ⟨N,run⟩ := resolve u h M hr hv hw
  refine ⟨N,?_⟩
  intro s live
  obtain ⟨p,start,hp,kp⟩ := unpackWhite (M:=M) (N:=M) u hd _ live
  let flag := (white d k b f).accept r v w
  refine FiniteLane.before (start.read (fun _ x => x.elim)) ?_
  have post (z : Thread) (hz : Compared .white flag p z) :
      FiniteLane P t (scratch .white t) N N z (WhiteOutput flag s) blank := by
    obtain ⟨e,path,g,keep⟩ := whiteReturn (M:=N) (N:=N) u flag z
      ((Live.refl hz.safe).cut hz.pc ⟨hz.result,trivial⟩)
    refine .plain (path.read (fun _ x => x.elim)) ⟨g,?_⟩
    intro i hi x hx
    exact keep _ hi _ (hz.frame i (hi.trans (by decide : 204 < 227)) (by simp [Site.call,Cutoff.whiteCall])
      _ (kp i (by omega) x hx))
  exact ((run p hp).bind post (fun _ e n => (n e).elim) (fun _ _ _ => rfl)).cast
    (fun _ => ⟨fun x => x.elim id False.elim,Or.inl⟩)

def savedFlag (pc : ℕ) (b : Bool) (pos : ℕ) :=
  point pc [(868,b.toNat),(869,0),(870,0),(871,0),(723,pos)]

def gadgetValue (b : Bool) (pos : ℕ) := point 3230 [(719,b.toNat),(723,pos)]

theorem separate (u : Ready .gadget P t) (accept : Bool) :
    Preserves P t 744 blank blank M N (point 3217 [(2878,accept.toNat),(723,pos)])
      (savedFlag 3220 accept pos) := by
  refine protectedPath (path:=.read (.block 2 []
        (.branch true .stop)) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases accept <;> exact path%[rfl,1,rfl,rfl,rfl,kept% 5]

theorem copyFlag (u : Ready .gadget P t) (accept : Bool) :
    Preserves P t 719 blank blank M N (savedFlag 3221 accept pos) (gadgetValue accept pos) := by
  refine preserves (path:=.read (.block 9 [] .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases accept <;> exact path%[rfl,9,rfl,rfl,kept% 2]

structure GadgetOutput (flag : Bool) (pos : ℕ) (s z : Thread) : Prop where
  value : Live z (gadgetValue flag pos)
  kept : ∀ i < 719, i ≠ 203 → ∀ x, s.regs i = some x → z.regs i = some x

theorem gadgetReturn (u : Ready .gadget P t) {flag : Bool}
    (h : Compared .gadget flag s z) (hp : s.regs 723 = some pos) :
    Path P t R M M (GadgetOutput flag pos s) z blank := by
  have p := h.frame 723 (by decide) (by decide) pos hp
  obtain ⟨i,path,hi,ki⟩ := separate (M:=M) (N:=M) u flag z
    ((Live.refl h.safe).cut h.pc ⟨h.result,p,trivial⟩)
  refine .before (path.read (fun _ v => v.elim)) (.clobber (d:=203) hi.safe ?_ ?_)
  · rw [u.code,hi.pc]; rfl
  intro y _
  have live : Live (i.set 203 y).adv (savedFlag 3221 flag pos) :=
    (hi.update 203 y).adv.cut rfl (kept% 5)
  obtain ⟨g,go,hg,kg⟩ := copyFlag (M:=M) (N:=M) u flag _ live
  refine .plain (go.read (fun _ v => v.elim)) ⟨hg,?_⟩
  intro j hj ne x hx
  apply kg _ hj
  simpa [TState.adv,TState.set,ne] using
    ki j (hj.trans (by decide : 719 < 744)) x (h.frame _ (hj.trans (by decide : 719 < 752))
      (fun e => ne (Option.some.inj e.symm)) _ hx)

theorem gadgetCall (u : Ready .gadget P t) (h : c.Valid) (M : Mem)
    (hr : r < 2^64) (hv : v < 2^64) (hw : w < 2^64) :
    ∃ N, ∀ s, Live s (gadgetSource c val r v w) → s.regs 723 = some pos →
      FiniteLane P t (scratch .gadget t) M N s (GadgetOutput (c.accept r v w) pos s)
        (scratch .gadget t) := by
  obtain ⟨N,run⟩ := resolve u h M hr hv hw
  refine ⟨N,?_⟩
  intro s live hs
  obtain ⟨p,start,hp,kp⟩ := unpackGadget (M:=M) (N:=M) u c _ live
  have choice : Path P t (scratch .gadget t) M M
      (fun z => Live z (c.entry .gadget r v w) ∧ z.regs 723 = some pos ∧
        ∀ i < 719, i ≠ 203 → ∀ x, s.regs i = some x → z.regs i = some x) p blank := by
    refine .clobber (d:=203) hp.safe ?_ ?_
    · rw [u.code,hp.pc]; rfl
    intro y _
    refine .done ⟨(hp.update 203 y).adv.cut rfl (kept% 96),?_,?_⟩
    · simpa [TState.adv,TState.set] using kp 723 (by decide) _ hs
    intro i hi ne x hx
    simpa [TState.adv,TState.set,ne] using kp i (hi.trans (by decide : 719 < 744)) _ hx
  refine FiniteLane.before (start.read (fun _ x => x.elim)) (choice.continueFinite ?_)
  rintro z ⟨g,posAt,frame⟩
  have post (b : Thread) (hb : Compared .gadget (c.accept r v w) z b) :
      FiniteLane P t (scratch .gadget t) N N b (GadgetOutput (c.accept r v w) pos s) blank := by
    exact (gadgetReturn (M:=N) (R:=scratch .gadget t) u hb posAt).lane.map fun e he =>
      ⟨he.value,fun i hi ne x hx => he.kept i hi ne x (frame i hi ne _ hx)⟩
  exact ((run _ g).bind post (fun _ e n => (n e).elim) (fun _ _ _ => rfl)).cast
    (fun _ => ⟨fun x => x.elim id False.elim,Or.inl⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
