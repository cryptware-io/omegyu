import sources from '../../src/generated/sources.json' with { type: 'json' };

// Locate the symbol in the published source independently of Lean's hover data.
export function counterPosition(text: string) {
  const lines = sources.snippets.Counter.split('\n');
  const row = lines.findIndex((line) => line.includes(text));
  if (row < 0) throw new Error(`Missing ${text} in Counter.lean`);
  const line = row + 1;
  const column = lines[row]!.indexOf(text) + 1;
  return { line, vim: `${line}G${column}|` };
}

export const apiDefinition = new RegExp(`#L${counterPosition('structure API').line}$`);
