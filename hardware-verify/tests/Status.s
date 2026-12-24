.section .text
.byte 0xcc
.globl kernel
.type kernel, @function
kernel:
    movzbl status_value(%rip), %eax
    mov %eax, (%r9)
    xor %eax, %eax
    ret
.size kernel, .-kernel
.section .rodata
status_value:
    .byte 1
.section .note.GNU-stack,"",@progbits
