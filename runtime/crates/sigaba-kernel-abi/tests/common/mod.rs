/// Sectionless ET_DYN with the ABI's one or two PT_LOAD segments.
pub fn elf(text: &[u8], rodata: &[u8]) -> Vec<u8> {
    let ro = (4096 + text.len()).next_multiple_of(4096);
    let mut b = vec![
        0;
        if rodata.is_empty() {
            4096 + text.len()
        } else {
            ro + rodata.len()
        }
    ];
    b[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    b[16] = 3;
    b[18] = 62;
    b[20] = 1;
    b[25] = 16;
    b[32] = 64;
    b[52] = 64;
    b[54] = 56;
    b[56] = if rodata.is_empty() { 1 } else { 2 };
    for (pos, flags, start, bytes) in [(64, 5, 4096, text), (120, 4, ro, rodata)] {
        if pos == 120 && bytes.is_empty() {
            break;
        }
        b[pos] = 1;
        b[pos + 4] = flags;
        for (i, v) in [start, start, start, bytes.len(), bytes.len(), 4096]
            .into_iter()
            .enumerate()
        {
            b[pos + 8 + 8 * i..pos + 16 + 8 * i].copy_from_slice(&(v as u64).to_le_bytes());
        }
        b[start..start + bytes.len()].copy_from_slice(bytes);
    }
    b
}
