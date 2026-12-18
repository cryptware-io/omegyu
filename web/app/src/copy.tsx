import { useState } from 'react';

export function Copy({
  value,
  label = 'Copy',
  compact = false,
}: {
  value: string;
  label?: string;
  compact?: boolean;
}) {
  const [message, set] = useState('');
  return (
    <button
      type="button"
      className={compact ? 'copy-action copy-icon' : 'copy-action'}
      aria-label={label}
      title={message || label}
      onClick={async () => {
        try {
          await navigator.clipboard.writeText(value);
          set('Copied');
        } catch {
          set('Select text to copy');
        }
        setTimeout(() => set(''), 2000);
      }}
    >
      {compact ? (
        <>
          <svg
            aria-hidden="true"
            width="17"
            height="17"
            viewBox="0 0 20 20"
            fill="none"
            stroke="currentColor"
            strokeWidth="1.6"
            strokeLinecap="round"
            strokeLinejoin="round"
          >
            {message === 'Copied' ? (
              <path d="m3 10 4 4 10-10" />
            ) : (
              <>
                <rect x="7" y="7" width="10.5" height="10.5" rx="2" />
                <path d="M4 13H3a1 1 0 0 1-1-1V4a2 2 0 0 1 2-2h8a1 1 0 0 1 1 1v1" />
              </>
            )}
          </svg>
          <span aria-live="polite">{message}</span>
        </>
      ) : (
        <>
          <span aria-hidden="true">{label}</span>
          <span aria-hidden="true">Copied</span>
          <span aria-live="polite">{message || label}</span>
        </>
      )}
    </button>
  );
}
