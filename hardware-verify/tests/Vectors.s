.intel_syntax noprefix
.text
lea r10,[r12+r13*8-8]
mov rax,[rip-4]
mov r8,[0x100]
adc rax,-1
mul r9
imul rax,rdx
imul rax,rdx,-2
ror rax,7
sar rax,cl
test rdx,rdx
jne .-2
sete spl
cmovg rax,rdx
call r10
jmp r11
ret
push r15
pop r15
movzx rax,spl
movsxd rax,edx
