import { Etching, Wafer } from './proof-plates';

const faces = {
  Library: [3, '#84d5ff'],
  Artifacts: [4, '#ff9a65'],
  'Lean playground': [5, '#77e1c4'],
} as const;

// Keep the illustration beside the title so it never sits behind the code.
export function WorkspaceTitle({ name }: { name: keyof typeof faces }) {
  const [index, color] = faces[name];
  return (
    <span className="workspace-title">
      <svg viewBox="0 0 120 94" aria-hidden="true" fill="none" strokeLinejoin="round">
        <Etching />
        <g stroke="var(--muted)" opacity=".46">
          <path
            d="M5 59 60 33 115 59 60 85ZM1 61 60 89 119 61M6 32v26m108-26v26M60 53v31"
            strokeDasharray="2 3"
          />
          <path d="M3 12h9m-4.5-4.5v9m98 0h9m-4.5-4.5v9" />
        </g>
        <g color={color}>
          <g transform="translate(60 51) scale(.28) translate(-196 0)">
            <Wafer index={2} />
          </g>
          <g className="cover">
            <g transform="translate(60 31) scale(.28) translate(-196 0)">
              <Wafer index={index} />
            </g>
          </g>
        </g>
      </svg>
      <span>{name}</span>
    </span>
  );
}
