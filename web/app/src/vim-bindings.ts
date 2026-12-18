import { Vim } from '@replit/codemirror-vim';
import { goToDefinition } from './hints';

Vim.defineAction('leanDefinition', (cm) => {
  goToDefinition(cm.cm6);
});
Vim.mapCommand('gd', 'action', 'leanDefinition', {}, { context: 'normal' });

export { getCM, vim } from '@replit/codemirror-vim';
