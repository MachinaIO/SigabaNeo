import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Extract
import SigabaNeoStd.Lattices.GPU.Run.Words

/-! Execution of the kernel shared by `slice` and `extractCoefficient`. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk extract_prog.decoded extract_kernel.body
    "tfhe_extract_param_0" "tfhe_extract_param_1" "tfhe_extract_param_2"
    "tfhe_extract_param_3" "tfhe_extract_param_4" "tfhe_extract_param_5" := by
  check_abi extract_prog extract_kernel

/-- Registers live at the head of iteration `k`. -/
private def exInv (N s : ℕ) (c d aA oA : UInt64) (k : ℕ) : SymRegs :=
  [(6, aA + UInt64.ofNat (8 * (2 * k))), (7, UInt64.ofNat N), (10, UInt64.ofNat k), (11, c), (12, d),
   (16, aA + UInt64.ofNat (8 * (2 * k + s))), (17, oA + UInt64.ofNat (8 * k))]

/-- The CRT digit of a limb pair, computed with the reciprocal of `79873`. -/
def exDigit (x y : UInt64) : UInt64 :=
  let z := ((if (y + UInt64.ofNat 79873).toNat < x.toNat then x else y + UInt64.ofNat 79873) - x) * UInt64.ofNat 11416
  z + hi64 z (UInt64.ofNat 230950935531526) * UInt64.ofNat 18446744073709471743

/-- The quotient by `65537 * 79873`. -/
def exDiv (t : UInt64) : UInt64 := shrw 64 (hi64 t (UInt64.ofNat 15135369563582514079)) (UInt64.ofNat 32)

/-- The rounded rescaling of the lifted pair, before truncation to 32 bits. -/
def exScale (x y : UInt64) : UInt64 :=
  let t := shl64 (exDigit x y * UInt64.ofNat 65537 + x) (UInt64.ofNat 16)
  shl64 (exDiv t) (UInt64.ofNat 16) + exDiv (shl64 (t + exDiv t * UInt64.ofNat 18446744068474914815) (UInt64.ofNat 16) +
    UInt64.ofNat 2617318400)

/-- One output word. -/
def exWord (c d x y : UInt64) : UInt64 := (exScale x y &&& c) + (x &&& d)

private theorem ptr_two (x : UInt64) (m : ℕ) :
    x + UInt64.ofNat (8 * m) + UInt64.ofNat 16 = x + UInt64.ofNat (8 * (m + 2)) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]; rfl

private theorem ex_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N s : ℕ} (hN' : N < 2 ^ 32) {c d aA oA x y : UInt64} {k : ℕ}
    (hk : k < N) (hC : (P.env default).code = extract_kernel.body)
    (hx : RdG P WL (aA + UInt64.ofNat (8 * (2 * k))) x)
    (hy : RdG P WL (aA + UInt64.ofNat (8 * (2 * k + s))) y)
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 19 (exInv N s c d aA oA k)) :
    ∃ st', Reach P WL st st' [(k, exWord c d x y)] ∧
      Abs st' (if k + 1 < N then 19 else 53) (exInv N s c d aA oA (k + 1)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 27 [y, x]
    ((44, exWord c d x y) :: exInv N s c d aA oA k) rfl ⟨hy, hx, by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.store hC k rfl rfl rfl hwr
  obtain ⟨s3, q3, h3⟩ := h2.block hC 5 []
    ((45, if k + 1 < N then 1 else 0) :: exInv N s c d aA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), congrArg some (ptr_two aA (2 * k)), rfl, congrArg some (idx_step k),
      rfl, rfl, congrArg some ((ptr_two aA (2 * k + s)).trans (by
        rw [show 2 * k + s + 2 = 2 * (k + 1) + s by ring])), congrArg some (ptr_step oA k), trivial⟩
  obtain ⟨s4, q4, h4⟩ := h3.latch hC (t := 19) rfl rfl
  exact ⟨s4, q1.andThen ((q2.andThen' q3).andThen' q4), h4.tail rfl⟩

theorem ex_terminates {N M s : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 32) (hs : s < 2) (hM : ∀ k < N, 2 * k + s < M)
    (c d : UInt64) (inViews : Fin 1 → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * M) :
    ptxSemantics.Terminates extract_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N, UInt64.ofNat s, c, d] 1 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N fun k => exWord c d (wordAt (inViews 0) (2 * k)) (wordAt (inViews 0) (2 * k + s))) := by
  refine terminates_of_reach_sized kernel_ok (N := N) _ (fun _ => M) inViews hsz ByteArray.empty 0
    (fun k => exWord c d (wordAt (inViews 0) (2 * k)) (wordAt (inViews 0) (2 * k + s))) _
    (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  obtain ⟨s1, q1, h1⟩ := h.block X.code 9 [pA, iD, oD, inA 0, UInt64.ofNat N]
    [(8, 0), (7, UInt64.ofNat N), (6, inA 0), (3, pA), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.inD 0, X.prm 0 (by simp), congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.fall X.code (t := 53) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2.block X.code 9 [UInt64.ofNat s, c, d, outA]
    (exInv N s c d (inA 0) outA 0) rfl
    ⟨X.prm 1 (by simp), X.prm 2 (by simp), X.prm 3 (by simp), X.outD, by simp [look], rfl, rfl, rfl, rfl, by
      change some (inA 0 + shl64 _ _) = _
      rw [shl64_ofNat (by omega), Nat.mul_zero, Nat.zero_add], by simp [look], trivial⟩
  obtain ⟨s4, q4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 19 else 53) (exInv N s c d (inA 0) outA k)) _
    (fun k hk st hst => ex_step hN' hk X.code (X.rd 0 _ (by have := hM k hk; omega)) (X.rd 0 _ (hM k hk)) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 53, _, q1.andThen (q2.andThen (q3.andThen q4)), h4, Or.inl ⟨rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU
