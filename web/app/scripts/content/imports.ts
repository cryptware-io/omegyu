// Each project import occupies a line. Lean resolves the toolchain imports.
export function projectImports(source: string): string[] {
  return Array.from(
    source.matchAll(/^import[ \t]+((?:Omegyu|Examples|Tests)(?:\.\w+)*)\b/gm),
    (match) => match[1]!,
  );
}
