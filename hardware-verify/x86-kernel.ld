/* SysV ABI v1. Use with ld -shared -Bsymbolic -z defs --build-id=none.
   Only the two page-separated file-backed segments are installed. */
OUTPUT_FORMAT(elf64-x86-64)
ENTRY(kernel)
PHDRS
{
  text PT_LOAD FLAGS(5);
  rodata PT_LOAD FLAGS(4);
}
SECTIONS
{
  .text 0x2000 : { *(.text .text.*) } :text
  .rodata ALIGN(0x1000) : { *(.rodata .rodata.*) BYTE(0) } :rodata
  .unsupported : {
    *(.data .data.* .bss .bss.* COMMON .got .got.* .plt .plt.*)
    *(.tdata* .tbss* .init* .fini* .rel .rel.* .rela .rela.*)
  }
  ASSERT(DEFINED(kernel), "missing kernel entry")
  ASSERT(SIZEOF(.unsupported) == 0, "kernel needs writable data or relocations")
  /DISCARD/ : {
    *(.dynamic .dynsym .dynstr .hash .gnu.hash .gnu.version*)
    *(.interp .comment .note* .eh_frame* .sframe)
  }
}
